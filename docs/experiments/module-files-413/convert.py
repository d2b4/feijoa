"""Turn layers of Feijoa/ into Lean `module` files (#413).

Every file of each layer, its barrel `Feijoa/<Layer>.lean` included, gets `module`, its imports
become `public import`, and its body is wrapped in `@[expose] public section`, so every definition
body stays visible to importers as before. A file that already starts with `module` is left alone.
A module file may import only module files, so layers go bottom-up (Syntax, then Rules, ...).

Usage: python3 convert.py <repo-root> [Layer ...]   (default: Syntax Rules)
"""
import pathlib, re, sys

root = pathlib.Path(sys.argv[1])
files = []
for layer in sys.argv[2:] or ["Syntax", "Rules"]:
    files += [root / f"Feijoa/{layer}.lean"] + sorted((root / f"Feijoa/{layer}").rglob("*.lean"))
for f in files:
    src = f.read_text()
    if re.match(r"\s*module\s*\n", src):
        continue
    lines = src.split("\n")
    i = 0
    out = []
    # header: blank lines, line comments and imports
    while i < len(lines) and (lines[i].strip() == "" or lines[i].startswith("--") or lines[i].startswith("import ")):
        l = lines[i]
        out.append("public " + l if l.startswith("import ") else l)
        i += 1
    body = lines[i:]
    while out and out[-1].strip() == "":
        out.pop()
    text = "module\n\n" + "\n".join(out) + "\n\n@[expose] public section\n"
    if body:
        text += "\n" + "\n".join(body)
    # A public statement may not name a private definition in a module file (Lean 4.36.0).
    # These two theorems state the fast dimension substitution through the private DSub.liftN,
    # and only their own file uses them.
    text = re.sub(r"^theorem (Dim|Cof)\.dsubstFastAt_eq ", r"private theorem \1.dsubstFastAt_eq ", text, flags=re.M)
    f.write_text(text)
print(len(files), "files")
