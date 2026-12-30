"""Times `feijoa lsp` on one module after changes to an import, with the server's own counts.

Works on a copy of `lib/`. Run it from the root of the repository, after `bash scripts/bazel.sh
build //lib/...`, whose files make the first check faster, or `build //:feijoa` for a check without
them. `FEIJOA_BIN` names another program:

    python3 docs/experiments/object-files/server_times.py Numbers.CutsAdd Numbers.Rationals

The first name is the module to check, and the second one of its imports. Each step is one request
in the same session, so it starts from what the step before left in memory.
"""

import os
import pathlib
import shutil
import sys
import tempfile
import time

ROOT = pathlib.Path.cwd()
sys.path.insert(0, str(ROOT / "tools"))
from feijoa_lsp_client import FeijoaLspSession  # noqa: E402


def main(module: str, imported: str) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        lib = pathlib.Path(tmp) / "lib"
        shutil.copytree(ROOT / "lib", lib)

        def path(name: str) -> pathlib.Path:
            return lib / (name.replace(".", "/") + ".fj")

        session = FeijoaLspSession(lib, feijoa_bin=os.environ.get("FEIJOA_BIN") or str(ROOT / ".bazel/bin/bin/feijoa"))

        def step(what: str) -> None:
            start = time.time()
            result = session.check(path(module), force=True)
            seconds = time.time() - start
            status = pathlib.Path(f"/proc/{session._proc.pid}/status").read_text()
            memory = next(int(x.split()[1]) for x in status.splitlines() if x.startswith("VmRSS"))
            print(f"{what:32} {seconds:5.2f} s  {memory // 1024:5} MB  ok={result['ok']}  {result['stats']}", flush=True)

        old = path(imported).read_text()
        step("first check")
        step("nothing changed")
        path(imported).write_text(old + "\n-- a comment\n")
        step("comment at the end of the import")
        path(imported).write_text(old.replace("\n\n", "\n\n-- a comment\n\n", 1))
        step("comment above its declarations")
        path(imported).write_text(old + "\ndef serverTimesNew : Nat := zero\n")
        step("new def in the import")
        path(imported).write_text(old + "\ndef serverTimesBad : Nat := tt\n")
        step("mistake in the import")
        path(imported).write_text(old)
        step("the mistake undone")
        session.close()


if __name__ == "__main__":
    main(*sys.argv[1:])
