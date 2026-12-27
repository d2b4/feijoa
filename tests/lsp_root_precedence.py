"""A directory the server scans after startup (an opened document's directory) must not replace a
module that a --root offers: batch `feijoa check` always uses the root's file (PR #1 self-review).
Usage: python3 tests/lsp_root_precedence.py <feijoa binary>; exit 0 when the root's module is kept."""
import pathlib, shutil, sys, tempfile
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession
binary = sys.argv[1]

# A module of lib/ that is quick to check, and one that it imports.
CLIENT, IMPORTED = "Foundations/Sums.fj", "Foundations/Logic.fj"


def check_around_draft(root, tmp):
    """Checks CLIENT under `root`, opens a draft in `tmp`, and checks CLIENT again from its file."""
    s = FeijoaLspSession(root_dir=root, feijoa_bin=binary)
    try:
        before = s.check(f"{root}/{CLIENT}")
        s.check(str(tmp / "Draft.fj"))
        return before, s.check(f"{root}/{CLIENT}", force=True)
    finally:
        s.close()


tmp = pathlib.Path(tempfile.mkdtemp())
try:
    (tmp / "Draft.fj").write_text("module Draft\n\ndef d : Nat := zero\n")
    # A different, false IMPORTED beside an unrelated draft.
    false_module = "module Foundations.Logic\n\ntheorem bad : Path Nat zero (succ zero) := <i> zero\n"
    (tmp / "Foundations").mkdir()
    (tmp / IMPORTED).write_text(false_module)

    # Control: a root whose own IMPORTED is the false one. CLIENT must be rejected there, or this test
    # could not tell which of the two files the server took.
    fooled = tmp / "fooled"
    shutil.copytree("lib/Foundations", fooled / "Foundations")
    (fooled / IMPORTED).write_text(false_module)
    before, _ = check_around_draft(fooled, tmp)
    assert not before["ok"], ("the false module goes unnoticed", before)

    before, after = check_around_draft("lib", tmp)
    assert before["ok"], (f"{CLIENT} before", before)
    print(f"{CLIENT} after opening the draft:", "ok" if after["ok"] else "REJECTED")
    sys.exit(0 if after["ok"] else 1)
finally:
    shutil.rmtree(tmp)
