"""`scripts/gates/cost_gaps.txt` gets no new line (docs/design/checker-cost.md, "The rule").

It compares the list with the one of the commit where this branch left `main`. So it needs git, and can't be a Bazel
test: `scripts/verify.sh` runs it, on a developer's machine and in `verify.yml`. If it can't compare, it fails.
"""

import subprocess
import sys

LIST = "scripts/gates/cost_gaps.txt"


def new_lines(old, new, same_lean):
    """The lines of `new` that `old` does not have. The kind of a function may change, because a bound on its calls
    moves it. Another Lean version changes the fingerprints. Then a line is new only if its function is."""

    def key(line):
        return line.split(" ", 1)[-1] if same_lean else line.split(": ", 1)[-1]

    def entries(text):
        return [line for line in text.splitlines() if line and not line.startswith("#")]

    seen = {key(line) for line in entries(old)}
    return [line for line in entries(new) if key(line) not in seen]


def main():
    def git(*args):
        return subprocess.run(["git", *args], capture_output=True, text=True)

    base = git("merge-base", "HEAD", "origin/main")
    if base.returncode != 0:
        sys.exit(f"{LIST} can't be compared with main: git finds no commit that HEAD and origin/main share.\n"
                 "Run `git fetch origin main`, in a shallow clone with `--unshallow`.\n" + base.stderr)
    base = base.stdout.strip()
    if git("cat-file", "-e", f"{base}:scripts/gates/cost_exceptions.txt").returncode != 0:
        print(f"    SKIPPED: {LIST} is not compared with main, because this branch left it before the rule (ADR-45)")
        return
    same_lean = git("diff", "--quiet", base, "--", "lean-toolchain").returncode == 0
    with open(LIST, encoding="utf-8") as f:
        new = new_lines(git("show", f"{base}:{LIST}").stdout, f.read(), same_lean)
    if new:
        sys.exit("\n".join([*new, f"These lines are new in {LIST}, which only gets shorter. "
                            "Prove a bound, or ask for an exception."]))
    print(f"    OK: {LIST} has no new " + ("line" if same_lean else "function (lean-toolchain changed, so a function "
                                         "that changed is not found)"))


if __name__ == "__main__":
    main()
