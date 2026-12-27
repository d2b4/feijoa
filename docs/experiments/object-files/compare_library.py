"""Check a module twice, from source and through object files, and compare the results.

Run from the repository root after `bash scripts/bazel.sh build //:feijoa`:

    python3 docs/experiments/object-files/compare_library.py [--jobs N] [--all | ROOT.fj]

ROOT defaults to lib/Lib.fj. With --all it is a module, made for the run, that imports every module of
lib/ and examples/. Every module that it imports is looked up in lib/ and examples/, and is
elaborated by its own `feijoa elaborate`, up to N at a time. The two checks must print the same
report and the same core.
"""

import argparse
import concurrent.futures as futures
import filecmp
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time

FEIJOA = ".bazel/bin/bin/feijoa"


def header(path):
    text = path.read_text(encoding="utf-8")
    name = re.search(r"^module\s+(\S+)", text, re.M)
    imports = re.findall(r"^import\s+(?:qualified\s+)?([\w.]+)", text, re.M)
    return (name.group(1) if name else None), imports


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--all", action="store_true")
    parser.add_argument("root", nargs="?", default="lib/Lib.fj")
    options = parser.parse_args()

    files, imports = {}, {}
    for root in ("lib", "examples"):
        for path in pathlib.Path(root).rglob("*.fj"):
            if "statements" not in path.parts:
                name, names = header(path)
                files[name], imports[name] = path, names

    closures = {}

    def closure(name):
        """Everything `name` imports, each module after its own imports."""
        if name not in closures:
            order = []
            for i in imports[name]:
                order += [m for m in closure(i) + [i] if m not in order]
            closures[name] = order
        return closures[name]

    with tempfile.TemporaryDirectory() as scratch:
        out = pathlib.Path(scratch)
        # Under its module's name, since a few files in examples/ are named differently.
        sources = out / "sources"
        for name, path in files.items():
            files[name] = sources / (name.replace(".", "/") + ".fj")
            files[name].parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, files[name])
        root = pathlib.Path(options.root)
        if options.all:
            root = sources / "Everything.fj"
            lines = ["module Everything", *(f"import {name}" for name in sorted(files))]
            root.write_text("\n".join(lines) + "\n", encoding="utf-8")
        target, names = header(root)
        files.setdefault(target, root)
        imports[target] = names
        modules = closure(target) + [target]

        def elaborate(name):
            args = [FEIJOA, "elaborate", str(files[name])]
            args += ["--write-interface", f"{out}/{name}.fji", "--write-core", f"{out}/{name}.fjo"]
            for i in closure(name):
                args += ["--interface", f"{out}/{i}.fji"]
            subprocess.run(args, check=True)

        start = time.time()
        waiting, running, done = list(modules), {}, set()
        with futures.ThreadPoolExecutor(options.jobs) as pool:
            while waiting or running:
                for name in [m for m in waiting if done.issuperset(imports[m])]:
                    running[pool.submit(elaborate, name)] = name
                    waiting.remove(name)
                finished, _ = futures.wait(running, return_when=futures.FIRST_COMPLETED)
                for f in finished:
                    f.result()
                    done.add(running.pop(f))
        print(f"elaborated {len(modules)} modules separately in {time.time() - start:.1f} s")
        for suffix in ("fji", "fjo"):
            size = sum(p.stat().st_size for p in out.glob(f"*.{suffix}"))
            print(f"  .{suffix} files: {size / 1e6:.2f} MB")

        def check(label, extra):
            args = [FEIJOA, "check", str(files[target]), "--root", str(sources)]
            args += ["--emit-core-dir", f"{out}/{label}"]
            start = time.time()
            run = subprocess.run(args + extra, stdout=subprocess.PIPE, text=True)
            if run.returncode:
                sys.exit(f"the check from {label} failed")
            print(f"check from {label}: {time.time() - start:.1f} s")
            return run.stdout

        core = [a for m in modules for a in ("--core", f"{out}/{m}.fjo")]
        same = check("core files", core) == check("source", [])
        a, b = out / "core files", out / "source"
        texts = sorted(p.relative_to(a) for p in a.rglob("*.fj"))
        assert len(texts) == len(modules)
        _, differ, errors = filecmp.cmpfiles(a, b, texts, shallow=False)
        print("same report:", same)
        print("modules whose core differs:", [str(p) for p in differ + errors] or "none")
        return 0 if same and not differ and not errors else 1


if __name__ == "__main__":
    sys.exit(main())
