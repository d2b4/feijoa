"""Checks the links, anchors, file names and numbering of the documents, the reserved words that the
grammar document lists, and that no current document states the number of headline theorems. Run it
from the repository root. As a Bazel test this is //:documents_test.
"""

import pathlib, re, sys, urllib.parse

root = pathlib.Path(".").resolve()

def github_slug(heading: str) -> str:
    s = re.sub(r'\[([^\]]+)\]\([^)]*\)', r'\1', heading)
    s = s.replace('`', '')
    s = s.strip().lower()
    out = []
    for ch in s:
        if ch.isalnum() or ch in ('_', '-', ' '):
            out.append('-' if ch == ' ' else ch)
    return ''.join(out)

def iter_non_fenced_lines(text: str):
    fence_char = None
    fence_len = 0
    for lineno, line in enumerate(text.splitlines(), 1):
        m = re.match(r'^\s*(`{3,}|~{3,})(.*)$', line)
        if m:
            tok = m.group(1)
            rest = m.group(2)
            if fence_char is None:
                fence_char = tok[0]
                fence_len = len(tok)
                continue
            elif tok[0] == fence_char and len(tok) >= fence_len and rest.strip() == "":
                fence_char = None
                fence_len = 0
                continue
        if fence_char is None:
            yield lineno, line

def collect_anchors(md_path: pathlib.Path):
    anchors = set()
    counts = {}
    for _, line in iter_non_fenced_lines(md_path.read_text(encoding='utf-8')):
        m = re.match(r'^#{1,6}\s+(.*?)\s*#*\s*$', line)
        if m:
            base = github_slug(m.group(1))
            n = counts.get(base, 0)
            counts[base] = n + 1
            anchors.add(base if n == 0 else f"{base}-{n}")
    return anchors

md_files = sorted(
    p for p in pathlib.Path(".").rglob("*.md")
    if ".bazel" not in p.parts and ".git" not in p.parts
)
anchor_cache = {p.resolve(): collect_anchors(p) for p in md_files}
errors = []
inline_link_re = re.compile(r'!?\[[^\]]*\]\(([^)\s]+)(?:\s+"[^"]*")?\)')
ref_def_re = re.compile(r'^\s*\[[^\]]+\]:\s*(\S+)')

for md in md_files:
    for lineno, line in iter_non_fenced_lines(md.read_text(encoding='utf-8')):
        targets = []
        m_ref = ref_def_re.match(line)
        if m_ref:
            targets.append(m_ref.group(1).strip('<>'))
        else:
            cleaned = re.sub(r'`[^`]*`', '', line)
            for m in inline_link_re.finditer(cleaned):
                targets.append(m.group(1))
        for raw in targets:
            if raw.startswith(('http://', 'https://', 'mailto:')):
                continue
            if '#' in raw:
                target_part, anchor = raw.split('#', 1)
                anchor = urllib.parse.unquote(anchor)
            else:
                target_part, anchor = raw, None
            target = (md.parent / target_part).resolve() if target_part else md.resolve()
            if target != root and root not in target.parents:
                errors.append(f"{md}:{lineno}: link escapes repository root '{raw}'")
            elif not target.exists():
                errors.append(f"{md}:{lineno}: dead link target '{raw}'")
            elif anchor is not None and target.suffix == '.md':
                known = anchor_cache.get(target)
                if known is None:
                    known = collect_anchors(target)
                    anchor_cache[target] = known
                if anchor not in known:
                    errors.append(f"{md}:{lineno}: broken anchor '#{anchor}' in '{raw}'")

# A proof-of-concept report is evidence for a plan gate. It must say whether its code can be
# replayed (a commit that holds it) or was not retained, so a project report is never mistaken
# for a reproducible result (2026-11-26 review, defect D11).
for poc in sorted(pathlib.Path("docs/experiments").glob("poc*.md")) if pathlib.Path("docs/experiments").is_dir() else []:
    if not re.search(r'(?m)^- \*\*Replay:\*\*', poc.read_text(encoding='utf-8')):
        errors.append(f"{poc}: missing '- **Replay:**' line (commit holding the spike, or 'not retained')")

# A document about the current state does not state the number of headline theorems. It would go
# stale (defect D11), and every pull request that adds a theorem would have to change the same line.
# Gate [4/7] prints the number. Records of past work keep the number they had.
history = re.compile(r'docs/(research-log|plan-history|defect-history|decisions|experiments)\b')
headline_count = re.compile(r'\d[`*]* (?:[\w-]+ )?headline (?:theorems|declarations)')
for md in md_files:
    if not history.match(md.as_posix()):
        for lineno, line in enumerate(md.read_text(encoding='utf-8').splitlines(), 1):
            if headline_count.search(line):
                errors.append(f"{md}:{lineno}: states the number of headline theorems, which goes stale")

# Since #331 a new research-log entry or ADR is its own file, with no shared list or summary table
# for two pull requests to collide on. So nothing else stops two of them from taking one ADR number:
# check the names and that every ADR number, in decisions.md or in decisions/, is used once.
entry_slug = r'[a-z0-9]+(?:-[a-z0-9]+)*\.md'
rl_dir = pathlib.Path("docs/research-log")
for f in sorted(rl_dir.iterdir()) if rl_dir.is_dir() else []:
    if f.name != "README.md" and not re.fullmatch(r'\d{4}-\d{2}-\d{2}-' + entry_slug, f.name):
        errors.append(f"{f}: research-log entry not named 'YYYY-MM-DD-<slug>.md'")
adr_defs = {}
dec_md = pathlib.Path("docs/decisions.md")
if dec_md.is_file():
    for lineno, line in iter_non_fenced_lines(dec_md.read_text(encoding='utf-8')):
        m = re.match(r'^###\s+ADR-(\d+):', line)
        if m:
            adr_defs.setdefault(int(m.group(1)), []).append(f"{dec_md}:{lineno}")
dec_dir = pathlib.Path("docs/decisions")
for f in sorted(dec_dir.iterdir()) if dec_dir.is_dir() else []:
    if f.name == "README.md":
        continue
    m = re.fullmatch(r'adr-(\d{2,})-' + entry_slug, f.name)
    if not m:
        errors.append(f"{f}: ADR file not named 'adr-NN-<slug>.md'")
        continue
    first = next((l for _, l in iter_non_fenced_lines(f.read_text(encoding='utf-8')) if l.strip()), "")
    if not re.match(r'^#\s+ADR-' + m.group(1) + r':', first):
        errors.append(f"{f}: first line is not the heading '# ADR-{m.group(1)}: <title>'")
    adr_defs.setdefault(int(m.group(1)), []).append(str(f))
for n, places in sorted(adr_defs.items()):
    if len(places) > 1:
        errors.append(f"ADR-{n:02d} is defined more than once: {', '.join(places)}")

# docs/design/surface-grammar.md lists the reserved words, which the two lexers define. A lexer arm
# spells a word as the characters after a prefix: none, 'B' under `match rest with`, or 'c', 'B'
# under `match rest2 with`.
grammar = pathlib.Path("docs/design/surface-grammar.md")
if grammar.is_file():
    lexed, arms = set(), 0
    for lexer in ("Feijoa/Frontend/Lexer.lean", "Feijoa/Frontend/Surface/Lexer.lean"):
        prefix = ""
        for line in pathlib.Path(lexer).read_text(encoding='utf-8').splitlines():
            m = re.match(r"\s*\| '(\w)' => match (rest2?) with", line)
            if m:
                prefix = ("c" if m.group(2) == "rest2" else "") + m.group(1)
            arms += line.count("=> .kw")
            for chars in re.findall(r"\[((?:'\w'(?:, )?)*)\] => \.kw", line):
                lexed.add(prefix + "".join(re.findall(r"'(\w)'", chars)))
    section = re.search(r'(?ms)^### Reserved keywords$(.*?)^#', grammar.read_text(encoding='utf-8'))
    listed = set(re.findall(r'`(\w+)`', section.group(1))) if section else set()
    if len(lexed) != arms or not lexed:
        errors.append(f"{grammar}: read {len(lexed)} reserved words from {arms} lexer arms; update this check to the lexers' layout")
    for w in sorted(lexed - listed):
        errors.append(f"{grammar}: reserved word '{w}' of the lexers is not listed under 'Reserved keywords'")
    for w in sorted(listed - lexed):
        errors.append(f"{grammar}: '{w}' is listed under 'Reserved keywords' but no lexer reserves it")

if errors:
    print("MARKDOWN LINK / ANCHOR AUDIT FAILED:", file=sys.stderr)
    for e in errors:
        print(f"  - {e}", file=sys.stderr)
    sys.exit(1)

print(f"    OK: Audited {len(md_files)} Markdown files (0 dead links, 0 broken anchors)")
