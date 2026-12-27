#!/usr/bin/env python3
"""Pack the outputs of `lake build -o <mappings>` as one archive.

Usage: pack-lake-cache.py <mappings> <archive.tgz>

Lake must have built with LAKE_ARTIFACT_CACHE=true, and LAKE_CACHE_DIR must
still name the same cache. The archive holds what `lake cache stage` writes,
without the linked programs: they are most of the size, and Lake links them
again in seconds. docs/testing.md (section 4) says how to restore it.
"""
import json
import pathlib
import subprocess
import sys
import tarfile
import tempfile

mappings, archive = sys.argv[1:]
with tempfile.TemporaryDirectory() as tmp:
    stage = pathlib.Path(tmp) / "stage"
    subprocess.run(["lake", "cache", "stage", mappings, str(stage)], check=True)
    outputs = stage / "outputs.jsonl"
    version, *lines = outputs.read_text(encoding="utf-8").splitlines()
    kept, programs = [], []
    for line in lines:
        _, output = json.loads(line)
        # A module's output is an `.ltar` and an object file's an `.o`; only a
        # linked program has a name without an extension.
        (kept if "." in output else programs).append((line, output))
    if not kept:
        sys.exit(f"{mappings} lists no module outputs")
    outputs.write_text("\n".join([version, *(line for line, _ in kept)]) + "\n", encoding="utf-8")
    names = sorted({output for _, output in kept})
    with tarfile.open(archive, "w:gz", compresslevel=6) as tar:
        for name in ["outputs.jsonl", *names]:
            tar.add(stage / name, arcname=name)
size = pathlib.Path(archive).stat().st_size
print(f"packed {len(names)} outputs in {size / 1e6:.0f} MB, without {len(programs)} linked programs")
