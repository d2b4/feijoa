"""The measurements of docs/design/finite-types-in-programs.md, in about two minutes:

    bash scripts/bazel.sh run //:lean_env -- python3 $PWD/docs/experiments/fin-extraction/measure.py LIB BEFORE TRIAL [LOOPS-OFF]

LIB is a lib/ that has Combinatorics.FiniteInjSurj. The others are programs built from the commits that the
research log names. LOOPS-OFF is the trial without its passes over the extracted program."""
import concurrent.futures as cf, os, pathlib, subprocess, sys, tempfile, time

here = pathlib.Path(__file__).parent
lib, progs = sys.argv[1], dict(zip(('before', 'trial', 'loops off'), sys.argv[2:]))
work = pathlib.Path(tempfile.mkdtemp())
bare = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_SRC_PATH')}

def run(*cmd, limit=30):
    start = time.time()
    try:
        p = subprocess.run([str(c) for c in cmd], capture_output=True, text=True, timeout=limit, cwd=work, env=bare)
    except subprocess.TimeoutExpired:
        return None, f'over {limit} s', limit
    return p.returncode, p.stdout + p.stderr, time.time() - start

def extract(name, entry, out):
    f = here / (entry.split('.')[0] + '.fj')
    return run(progs[name], 'extract', '--root', lib, '--fuel', 100000000, f, '--entry', entry, '--output', out)

def text(path):
    return path.read_text().split('def exported ')[1].split('def exportSig')[0]

print('| Extraction | ' + ' | '.join(progs) + ' |')
for e in ('control_nat1000', 'control_slot', 'ones10', 'ones100', 'ones1000', 'ones', 'sum_squares', 'repeat_squares',
          'repeat_fin', 'refused14', 'refused16'):
    row = []
    for name in progs:
        out = work / 'o.lean'
        code, msg, t = extract(name, 'Fin.' + e, out)
        row.append(f'{t:.2f} s, {len(text(out)):,} characters' if code == 0 else f'refused, {t:.2f} s' if code else msg)
    print(f'| `{e}` | ' + ' | '.join(row) + ' |', flush=True)
for e in ('repeated_10', 'repeated_20', 'repeated_in', 'classes_100', 'classes_in'):
    row = []
    for name in list(progs)[:2]:
        out = work / 'o.lean'
        code, msg, t = extract(name, 'Library.' + e, out)
        row.append(f'{t:.1f} s, {len(text(out)):,} characters' if code == 0 else f'refused, {t:.1f} s' if code else msg)
    print(f'| `{e}`, with its imports | ' + ' | '.join(row) + ' |', flush=True)

ORDINARY = {'sum_squares': '''
  let mut s := 0
  for i in [0:n] do s := s + i * i
  IO.println s''', 'repeat_squares': '''
  let mut r := false
  for i in [0:n] do
    for j in [0:i] do
      if j * j == i * i then r := true
  IO.println r''', 'repeat_fin': '''
  let mut r := false
  for i in [0:n] do
    for j in [0:i] do
      if j % (n + 1) == i % (n + 1) then r := true
  IO.println r'''}
LEAN = '''
def F : Nat → Type
  | 0 => Empty
  | n+1 => Sum (F n) Unit
def total : (n : Nat) → (F n → Nat) → Nat
  | 0, _ => 0
  | n+1, c => total n (fun x => c (.inl x)) + c (.inr ())
def toNat : (n : Nat) → F n → Nat
  | n+1, .inl y => toNat n y
  | n+1, .inr _ => n
def total' : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, c => total' n (fun x => c x.castSucc) + c (Fin.last n)
'''
main = 'def main (a : List String) : IO Unit := do\n  let n := a[0]!.toNat!'
src = {'ord_' + k: main + v for k, v in ORDINARY.items()}
src['lean_same'] = LEAN + main + '\n  IO.println (total n (fun x => toNat n x * toNat n x))'
src['lean_fin'] = LEAN + main + "\n  IO.println (total' n (fun x => x.val * x.val))"
for name in list(progs)[1:]:
    for e in ORDINARY:
        out = work / f'{name.split()[0]}_{e}.lean'
        assert extract(name, 'Fin.' + e, out)[0] == 0
        src[out.stem] = out.read_text()
for k, s in src.items(): (work / f'{k}.lean').write_text(s)
def build(k):
    for cmd in (['lean', '-c', f'{k}.c', f'{k}.lean'], ['leanc', '-O3', '-o', k, f'{k}.c']):
        code, msg, _ = run(*cmd, limit=100)
        assert code == 0, msg
with cf.ThreadPoolExecutor(4) as p: list(p.map(build, src))
print('\n| Native program | 1,000 | 10,000 | 100,000 (sums only) |')
limit = 6
for k in sorted(src, key=lambda k: k.split('_', 1)[::-1]):
    row, seen = [], None
    for n in (1000, 10000, 100000)[:2 if 'repeat' in k else 3]:
        times = []
        for _ in range(3 if seen is None or seen < 0.3 else 1):
            code, msg, t = run(work / k, n if k.startswith(('ord', 'lean')) else f'[{n}]', limit=limit)
            times.append(t); seen = min(times)
            if code != 0: break
        row.append(f'{seen:.3f} s' if code == 0 else msg.strip()[:40] or f'exit {code}')
        if code != 0: break
    print(f'| `{k}` | ' + ' | '.join(row) + ' |', flush=True)
