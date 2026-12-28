"""Print the source and the core file of each library module, imports first (for CheckAlone.lean)."""

import pathlib
import re

src={}
for p in pathlib.Path('lib').rglob('*.fj'):
    t=re.sub(r"--[^\n]*","",p.read_text()); m=re.search(r"\bmodule\s+([\w.]+)",t)[1]
    src[m]=(p,re.findall(r"^\s*import\s+(?:qualified\s+)?([\w.]+)",t,re.M))
out=[];seen=set()
def go(m):
    if m in seen: return
    seen.add(m)
    for i in src[m][1]: go(i)
    out.append(m)
for m in sorted(src): go(m)
for m in out: print(src[m][0]); print(f".bazel/bin/lib/{m}.fjo")
