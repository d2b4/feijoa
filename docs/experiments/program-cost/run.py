"""Reruns the experiment of docs/design/program-cost.md, in about a minute with a warm build.
Run it on commit 540fbf4: later versions of CoreIR have kinds of fold and operations that its Lean files do not know.

    bash scripts/bazel.sh build //:feijoa
    bash scripts/bazel.sh run //:lean_env -- python3 $PWD/docs/experiments/program-cost/run.py $PWD /tmp/program-cost

It checks the two theorems of Tie.lean. For each entry it extracts the program, writes its steps function in
Feijoa (S_<entry>.fj), checks the proofs about it, compares that function with the count in Lean, and measures
steps and native instructions.
The last part needs valgrind and prints `-` without it."""
import concurrent.futures as cf, json, os, pathlib, re, shutil, subprocess, sys

repo, work = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
here, feijoa = repo / 'docs/experiments/program-cost', repo / '.bazel/bin/bin/feijoa'
work.mkdir(parents=True, exist_ok=True)
roots = ['--root', str(repo / 'lib'), '--root', str(work)]
env = dict(os.environ, LEAN_PATH=os.environ['LEAN_PATH'] + ':' + str(work))
bare = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_SRC_PATH')}

def run(*cmd, env=env, check=True, **kw):
    p = subprocess.run([str(c) for c in cmd], capture_output=True, text=True, cwd=work, env=env, **kw)
    if check and p.returncode:
        sys.exit(f"{' '.join(map(str, cmd))}\n{p.stdout}{p.stderr}")
    return p

for f in [*here.glob('*.fj'), *here.glob('*.lean')]:
    shutil.copy(f, work)
for m in ('CountSteps', 'Quote'):
    run('lean', '-o', f'{m}.olean', f'{m}.lean')

up = lambda n: list(range(n))
jobs = [[1, 3], [2, 0], [3, 9], [4, 20], [5, 2]]
SIZES = {  # entry: inputs that grow
    'Sort.mergeNat': [[up(n), up(n)] for n in (4, 6, 8, 10)],
    'Sort.mergeDNat': [[up(n), up(n)] for n in (50, 100, 200, 400)],
    'Merge.mergeF': [[up(n), up(n)] for n in (50, 100, 200, 400)],
    'Queue.answers': [[[1] * n + [0] * n] for n in (50, 100, 200, 400)],
    'Robin.robin': [[n, jobs] for n in (50, 100, 200, 400)],
    'Adv.digitsOf': [[n] for n in (4, 8, 12, 16, 20)],
    'Adv.one': [[n] for n in (20, 40, 80)],
    'Adv.lets': [[n] for n in (20, 40, 80)],
    'Adv.passed': [[n] for n in (20, 40, 80)],
    'Share.shared': [[n, 20] for n in (50, 100, 200)],
    'Share.unshared': [[n, 20] for n in (50, 100, 200)],
}
PROVED = {  # entry: (module with the proof, small inputs to compare the two counts on)
    'Queue.answers': ('AnswersBound', [[[]], [[2, 3, 0, 4, 0, 0, 0]]]),
    'Robin.robin': ('RobinBound', [[0, []], [4, [[1, 1], [2, 0]]]]),
    'Merge.mergeF': ('MergeBound', [[[], []], [[1, 3], [2]]]),
}

def program(entry, module, main):
    """The extracted program without its codec, and with another `main`."""
    text = (work / f'{entry}.lean').read_text()
    text = re.sub(r'^import Feijoa.Extract.KernelRfl\n', '', text, flags=re.M)
    text = text.replace('import Feijoa.Extract.Codec', f'import Feijoa.Extract.Codec\nimport {module}', 1)
    keep, skip = [], False
    for line in text.splitlines():
        if re.match(r'def exported :|theorem exported_matches_ir|def main', line): skip = True
        elif re.match(r'def exportedIR|def exportSig', line): skip = False
        if not skip: keep.append(line)
    return '\n'.join(keep) + f'\n{main}\n'

def prepare(entry):
    name = entry.split('.')[1]
    source = work / f"{entry.split('.')[0]}.fj"
    run(feijoa, 'extract', *roots, source, '--entry', entry, '--verify', '--output', f'{entry}.lean')
    run(feijoa, 'extract', *roots, source, '--entry', entry, '--output', f'{entry}.native.lean')
    (work / f'{entry}.count.lean').write_text(program(entry, 'CountSteps',
        'def main (args : List String) : IO UInt32 := Feijoa.Extract.countMain exportSig exportedIR args'))
    if entry in PROVED:
        (work / f'{entry}.quote.lean').write_text(program(entry, 'Quote',
            f'def main : IO Unit := IO.print (Feijoa.Extract.quoteEntry "{name}_steps" exportSig exportedIR)'))
        (work / f'S_{name}.fj').write_text(f'module S_{name}\nimport Foundations.Prelude\nimport Foundations.Naturals\nimport Steps\n'
            + run('lean', '--run', f'{entry}.quote.lean').stdout)
    if shutil.which('valgrind') and run('lean', '-c', f'{entry}.c', f'{entry}.native.lean', env=bare, check=False).returncode == 0:
        run('leanc', '-O3', '-o', f'{entry}.bin', f'{entry}.c', env=bare)

def steps(entry, args):
    return int(run('lean', '--run', f'{entry}.count.lean', json.dumps(args)).stdout)

def instructions(entry, args):
    if not (work / f'{entry}.bin').exists(): return None
    p = run('valgrind', '--tool=callgrind', '--callgrind-out-file=/dev/null', f'./{entry}.bin', json.dumps(args))
    return int(re.search(r'Collected : (\d+)', p.stderr)[1])

def bound(entry):
    module = PROVED[entry][0]
    report = run(feijoa, 'check', *roots, work / f'{module}.fj').stdout
    return next(l.strip() for l in report.splitlines() if f'{module}.' in l and '_bound' in l)

def agree(entry, args):  # running the steps function takes up to 20 s, because extraction computes it in part
    S = 'S_' + entry.split('.')[1]
    out = run(feijoa, 'extract', *roots, work / f'{S}.fj', '--entry', f'{S}.{S[2:]}_steps', '--run', json.dumps(args)).stdout
    if json.loads(out)[0] != steps(entry, args): sys.exit(f'{entry} {args}: the two counts differ')
    return f'{entry} {json.dumps(args)}: both counts give {json.loads(out)[0]}'

with cf.ThreadPoolExecutor(os.cpu_count()) as ex:
    tie = ex.submit(run, 'lean', 'Tie.lean')  # prints the axioms of its theorems
    list(ex.map(prepare, SIZES))
    checks = [ex.submit(bound, e) for e in PROVED] + [ex.submit(agree, e, a) for e in PROVED for a in PROVED[e][1]]
    todo = [(e, a) for e in SIZES for a in SIZES[e]]
    counted, native = ex.map(lambda t: steps(*t), todo), ex.map(lambda t: instructions(*t), todo)
    print(tie.result().stdout, end='')
    for c in checks: print(c.result(), flush=True)
    for (e, a), s, n in zip(todo, counted, native):
        text = json.dumps(a, separators=(',', ':'))
        print(f"{e:16}{text if len(text) < 24 else str(len(text)) + ' characters':>40}{s:>10}{'-' if n is None else n:>12}")
