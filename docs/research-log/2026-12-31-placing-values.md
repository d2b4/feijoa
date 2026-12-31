# 2026-12-31 — One Walk That Gives Each Value Its Place (#631)

- **Question:** the pass that moves values into the branches that use them went through the rest of the program at each `let`. Which algorithm does not, and can the time be proved? The answer is the [design note](../design/extraction-placement.md).
- **Where it came from:** compilers have a pass for this, floating inwards. The paper of 1996 says where a value may go, and GHC's source has the two walks. The design departs from both where a strict language has to.
- **What the proof found that the tests had not:**
  - A value can be used by two others that get their place at the same node, by one of them through a third. It has to count as used twice. The first version of the walk counted it once, passed it on into both and would have computed it in each. No test had such a program, and `FeijoaTests/Extract.lean` has one now (`bothUse`).
  - The walk gives up when its budget is used up, and then the old program is kept. The budget was a guess (`4 * nodes + 4`). The proof that the walk always gives a program (`IRExpr.placeAll_isSome`) needs a budget that is at least the proved number of steps, so that is what it is now.
- **How the bound was proved:** by paying ahead. A node is looked at again after a value got its place there, so counting each node once is not enough. The value pays for the second look.
- **What came for nothing:** the bound on the size of the new program. Each step writes at most eight nodes, so it follows from the bound on the steps.
- **Replay:** `bash tests/boundaries.sh --filter '[#631]'`.
