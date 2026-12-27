# Research log entries

Since 2026-12-17 (#331) each dated trial, measurement or revised hypothesis is its own file in this directory. The entries up to that date stay in [research-log.md](../research-log.md#trial-and-investigation-log), where their headings and the links to them keep working. The research questions Q1–Q11 also stay in that file.

**Why:** parallel pull requests all prepended to one list in `research-log.md` and kept colliding there. On #322 that cost two conflict-fix rounds and about 40 minutes. Separate files do not collide. What would change this: entries that need editing together more often than they are added.

**Adding an entry:**
- Name the file `YYYY-MM-DD-<slug>.md`, with the date of the trial and a short lowercase slug of letters, digits and hyphens, such as `2026-12-17-extwhnf-counted-sources.md`. Gate `[7/7]` of `scripts/verify.sh` checks the name.
- Start it with a level-1 heading of the same date and a title, such as `# 2026-12-17 — extWhnfTm as a Counted Source (#124)`, and keep the bullets the log has used: **Change**, **Proofs** (with the `#print axioms` output), **Audit**, **Run time**, **Replay**, as they apply.
- In **Replay** (or anywhere else), do not cite a bare commit SHA from a pull request branch that will be squashed or reverted before merge: `main` accepts only squash merges, so those commits are absent from `main`'s history (e.g., `0a02253` from #438). Name the pull request number and fetch ref alongside the SHA (such as `commit <sha> on PR #<N>, fetchable via git fetch origin pull/<N>/head`), or cite only commits already on `main`.
- Do not add the entry to an index, a table or `research-log.md`. A directory listing sorted by name is the chronological index.
- Link to an entry by its file, as in `docs/research-log/2026-12-17-<slug>.md`. Paths in an entry are relative to this directory, so the repository root is `../../`.
- To revise an earlier entry's conclusion, write a new entry that links to it. Correct an earlier entry in place only for an error of fact.
