#!/usr/bin/env python3
"""Delete build outputs in .lake whose Lean source no longer exists.

A saved build is restored, extended and saved again after each merge (issue
#6). Without this, the outputs of deleted and renamed modules would stay in it,
where a check that runs `lean` directly could still import them.
"""
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
SOURCES = (ROOT, ROOT / "tools")  # the source directories in lakefile.toml

removed = 0
for out in (ROOT / ".lake/build/lib/lean", ROOT / ".lake/build/ir"):
    for path in sorted(p for p in out.rglob("*") if p.is_file()):
        module = path.relative_to(out).with_name(path.name.split(".")[0] + ".lean")
        if not any((src / module).exists() for src in SOURCES):
            path.unlink()
            removed += 1
print(f"removed {removed} build outputs without a source file")
