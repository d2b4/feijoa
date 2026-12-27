#!/usr/bin/env python3
"""Check that Bazel's compiled Lean files are those of a Lake build of the same sources.

Usage: python3 scripts/compare-lake-bazel.py LAKE_BUILD BAZEL_BIN

LAKE_BUILD is a `.lake/build`, such as the one in the release `saved-build`; BAZEL_BIN is
`.bazel/bin` after a build with `--remote_download_outputs=all`, without which Bazel leaves out what
it found in a cache. Every compiled file that Lake has must be there. The `.ilean`, `.ir`, C and
object files must have the same bytes, and a public or private `.olean` that differs is only listed:
on one of three machines Lean itself wrote slightly different `.olean` files for 21 modules, every
time (docs/research-log/2026-12-27-verify-on-bazel.md). The linked programs are not compared,
because Lake links the objects in another order.
"""
import filecmp
import pathlib
import sys

SUFFIXES = (".olean", ".olean.server", ".olean.private", ".ilean", ".ir", ".ir.sig", ".c")
OBJECT = ".c.o.export"


def lake_files(build):
    """Yield each compiled file with the path that Bazel gives it."""
    for top in (build / "lib" / "lean", build / "ir"):
        for f in sorted(top.rglob("*")):
            rel = str(f.relative_to(top))
            if not f.is_file():
                continue
            if rel.endswith(OBJECT):
                yield f, rel.removesuffix(OBJECT) + ".o"
            elif rel.endswith(SUFFIXES):
                yield f, rel


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    lake, bazel = map(pathlib.Path, sys.argv[1:])
    counts = {}
    problems = []
    oleans = []
    for f, rel in lake_files(lake):
        other = bazel / rel
        if not other.is_file():
            problems.append(f"missing from the Bazel build: {rel}")
        elif not filecmp.cmp(f, other, shallow=False):
            (oleans if rel.endswith((".olean", ".olean.private")) else problems).append(f"differs: {rel}")
        kind = "".join(pathlib.PurePath(rel).suffixes)
        counts[kind] = counts.get(kind, 0) + 1
    # A wrong path must not pass as "nothing differs".
    for kind in (".olean", ".ilean", ".c", ".o"):
        if not counts.get(kind):
            problems.append(f"no {kind} file under {lake}")
    if problems:
        print(f"LAKE / BAZEL COMPARISON FAILED ({len(problems)}):", file=sys.stderr)
        for p in problems[:50]:
            print(f"  - {p}", file=sys.stderr)
        sys.exit(1)
    listed = ", ".join(f"{n} {kind}" for kind, n in sorted(counts.items()))
    same = sum(counts.values()) - len(oleans)
    print(f"    OK: {same} of {sum(counts.values())} compiled files identical in both builds ({listed})")
    if oleans:
        print(f"    NOTE: {len(oleans)} .olean file(s) differ, which some machines cause:")
        for o in oleans:
            print(f"      - {o}")


if __name__ == "__main__":
    main()
