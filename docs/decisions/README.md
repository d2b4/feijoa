# Decision records from ADR-24 on

Since 2026-12-17 (#331) each new architectural decision record is its own file in this directory. ADR-01 to ADR-23, the status labels and their summary table stay in [decisions.md](../decisions.md), where their headings and the links to them keep working.

**Why:** a new ADR used to add both a record and a row of the summary table in `decisions.md`, and parallel pull requests collided there. Separate files do not collide. What would change this: records that need editing together more often than they are added.

**Adding a record:**
- Take the next number above every ADR in `decisions.md` and in this directory, and name the file `adr-NN-<slug>.md` with a short lowercase slug of letters, digits and hyphens, such as `adr-24-per-entry-logs.md`. Gate `[7/7]` of `scripts/verify.sh` rejects a misnamed file and a number used twice, so a pull request that took the same number as one merged before it fails at its rebase and renumbers.
- Start it with a level-1 heading `# ADR-NN: <title>` and give the fields the earlier records use: **Status** (one of the labels in [decisions.md](../decisions.md)), **Decision**, **Rationale**, **Consequences** and **Revisit if**.
- Do not add a row to the summary table in `decisions.md`. A directory listing sorted by name lists the records.
- Link to a record by its file, as in `docs/decisions/adr-24-<slug>.md`. Paths in a record are relative to this directory, so the repository root is `../../`.

**Changing a record:** a record changes where it lives. Revise ADR-01 to ADR-23 in `decisions.md`, and their summary-table row only when the status or the preference changes. Revise a later record in its own file. The owner's rules on who may change which record are in [decisions.md](../decisions.md) and [organization.md](../organization.md#how-preferences-and-decisions-evolve).
