#!/usr/bin/env python3
"""Count the separate agents' answers that a carry-over rule would have saved.

docs/design/statement-changes.md, "A later commit needs a fresh answer", uses this count. Run from
anywhere, with `gh` able to read the repository:

    python3 -I docs/experiments/statement-changes/count_fresh_answers.py SINCE UNTIL

SINCE and UNTIL are times such as 2026-12-27T00:00:00Z. The script reads every comment on a pull
request that was written between them.

- **An answer** is a comment that has the line `Decided without asking the owner:`, which section 5 of
  the guidelines asks of every separate answer, that speaks of a separate agent, of section 4 or of an
  independent review in its first 400 characters, and that names a commit in its first 900. A comment
  that quotes an answer in full passes too, so the first number can be a little high.
- **A later answer** is one whose commit differs from the commit of the answer before it on the same
  pull request, in the order in which the answers were written.
- **The rule would have applied** to a later answer if the earlier commit is an ancestor of the later
  one and the difference between the two changes none of the files in LISTED.

The script prints the three numbers and each answer of the last kind with its decision.
"""
import collections, json, re, subprocess, sys

REPO = "d2b4/feijoa"
LISTED = re.compile(r"^(Feijoa/|.*\.fj$|docs/design/specification\.md$|docs/design/quality-goals\.md$|"
                    r"docs/statement-review-guidelines\.md$|docs/decisions\.md$|docs/decisions/)")


def api(path):
    run = subprocess.run(["gh", "api", path], capture_output=True, text=True)
    return json.loads(run.stdout) if run.returncode == 0 else None


def comments(since, until):
    page = 1
    while True:
        batch = api(f"repos/{REPO}/issues/comments?since={since}&per_page=100&page={page}")
        if not batch:
            return
        for c in batch:
            if since <= c["created_at"] < until and "/pull/" in c["html_url"]:
                yield c
        page += 1


def main(since, until):
    answers = collections.defaultdict(list)
    for c in comments(since, until):
        body = c["body"] or ""
        if "Decided without asking the owner:" not in body:
            continue
        if not re.search(r"(?i)separate|section 4|independent", body[:400]):
            continue
        named = re.search(r"\b([0-9a-f]{40})\b", body[:900]) or re.search(r"`([0-9a-f]{7,40})`", body[:900])
        if not named:
            continue
        number = int(c["issue_url"].rsplit("/", 1)[1])
        decision = re.search(r"(?im)^.*\bDecision:.*$", body) or re.search(r"(?im)^.*\bDecision\b.*$", body)
        answers[number].append((c["created_at"], named.group(1), c["html_url"],
                                decision.group(0).strip()[:150] if decision else ""))
    total = sum(len(a) for a in answers.values())
    print(f"{total} answers on {len(answers)} pull requests")
    later, applies = 0, []
    for number, rows in sorted(answers.items()):
        rows.sort()
        previous = rows[0][1]
        for _, commit, url, decision in rows[1:]:
            if commit.startswith(previous[:7]) or previous.startswith(commit[:7]):
                continue
            later += 1
            diff = api(f"repos/{REPO}/compare/{previous}...{commit}")
            if diff is None:
                print(f"  #{number} {commit[:7]}: GitHub cannot compare it with {previous[:7]}")
            elif diff["status"] == "ahead":
                files = [f["filename"] for f in diff["files"]]
                if len(files) >= 300:
                    print(f"  #{number} {commit[:7]}: 300 or more files changed, taken as touching the list")
                elif not any(LISTED.match(f) for f in files):
                    applies.append((number, previous[:7], commit[:7], len(files), url, decision))
            previous = commit
    print(f"{later} of them are for a later commit than the answer before")
    print(f"{len(applies)} of those are for a commit that changes none of the listed files since that answer:")
    for number, previous, commit, files, url, decision in applies:
        print(f"  #{number} {previous}..{commit} ({files} files) {url}\n      {decision}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    main(*sys.argv[1:])
