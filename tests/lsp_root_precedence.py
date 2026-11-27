"""A directory the server scans after startup (an opened document's directory) must not replace a
module that a --root offers: batch `feijoa check` always uses the root's file (PR #1 self-review).
Usage: python3 tests/lsp_root_precedence.py <feijoa binary>; exit 0 when the root's module is kept."""
import pathlib, shutil, sys, tempfile
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession
binary = sys.argv[1]
tmp = pathlib.Path(tempfile.mkdtemp())
try:
    (tmp / "Combinatorics").mkdir()
    (tmp / "Draft.fj").write_text("module Draft\n\ndef d : Nat := zero\n")
    # A different, false Combinatorics.NatPow beside an unrelated draft.
    (tmp / "Combinatorics" / "NatPow.fj").write_text(
        "module Combinatorics.NatPow\n\ntheorem bad : Path Nat zero (succ zero) := <i> zero\n")
    s = FeijoaLspSession(root_dir="lib", feijoa_bin=binary)
    try:
        r1 = s.check("lib/Lib.fj")
        assert r1["ok"], ("Lib.fj before", r1)
        s.check(str(tmp / "Draft.fj"))
        r2 = s.check("lib/Lib.fj", force=True)
        print("Lib.fj after opening the draft:", "ok" if r2["ok"] else "REJECTED")
        sys.exit(0 if r2["ok"] else 1)
    finally:
        s.close()
finally:
    shutil.rmtree(tmp)
