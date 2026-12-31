#!/usr/bin/env python3
"""Put the evaluator that shares in the place of the present one, to measure the program before the checker
calls it.

    git worktree add --detach /tmp/new HEAD
    python3 -I docs/experiments/shared-evaluation/replace_evaluator.py /tmp/new
    cd /tmp/new && bash scripts/bazel.sh build //:feijoa-unproved    # .bazel/bin/bin/feijoa-unproved

It moves the new evaluator into Feijoa/Kernel/Eval/Base.lean, in front of the present one, and marks the
present one `implemented_by` it. So Lean's proofs still speak of the present evaluator, and the compiled
program runs the new one. That is for a measurement only: ADR-04 forbids `implemented_by` in the product.
It fits the tree of the pull request that added the new evaluator (#687).
"""
import pathlib, re, sys

root = pathlib.Path(sys.argv[1]) / "Feijoa/Kernel/Eval"
base, shared = root / "Base.lean", root / "Shared/Eval.lean"
old, new = base.read_text(encoding="utf-8"), shared.read_text(encoding="utf-8")
assert "implemented_by" not in old, "the tree was changed already"

at = old.rindex("mutual", 0, old.index("\n  def whnfTy "))
present, count = re.subn(r"\n  def (whnfTy|whnfTm) ", r"\n  @[implemented_by Shared.\1] def \1 ", old[at:])
assert count == 2
body = new[new.index("namespace Feijoa.Kernel.Shared"):]
base.write_text("import Feijoa.Kernel.Eval.Shared.Table\n" + old[:at] + "end Feijoa.Kernel\n\n" + body
                + "\nnamespace Feijoa.Kernel\nopen Feijoa.Syntax\nvariable [cmp : GlueCmp]\n\n" + present,
                encoding="utf-8")
shared.write_text("import Feijoa.Kernel.Eval.Base\n", encoding="utf-8")
