"""An open document must not stand in for a module a --root offers unless it is the root's own file
(PR #1 reviews): batch `feijoa check` always loads the root's file. A buffer of the root's file
itself still replaces it, so unsaved edits reach its importers, however the client names the file:
through a percent-encoded URI (a root whose directory name has a space, or is not ASCII) or through
a symlink. A stray copy also never becomes the module's last good text, so a broken buffer of the
root's file falls back to the root's own text.
Usage: python3 tests/lsp_open_doc_precedence.py <feijoa binary>; exit 0 when every case holds."""
import os, pathlib, shutil, sys, tempfile
sys.path.insert(0, "tools")
from feijoa_lsp_client import FeijoaLspSession, path_to_uri, uri_to_path

binary = sys.argv[1]
DEP0 = "module Q.Dep\n\ndef v : Nat := zero\n"
DEP1 = "module Q.Dep\n\ndef v : Nat := succ zero\ndef strayOnly : Bool := true\n"
BROKEN = "module Q.Dep\n\ndef v : Nat := ) (\n"
CLIENT = "module Client\n\nimport Q.Dep\n\ntheorem t : Q.Dep.v = zero := <i> zero\n"
failures = []


def has_error(diags):
    return any(d.get("severity") == "error" for d in diags)


def setup(tmp, root_dir_name, via_symlink):
    root = tmp / root_dir_name
    (root / "Q").mkdir(parents=True)
    (tmp / "work").mkdir()
    (tmp / "stray" / "Q").mkdir(parents=True)
    dep = root / "Q" / "Dep.fj"
    dep.write_text(DEP0, encoding="utf-8")
    stray = tmp / "stray" / "Q" / "Dep.fj"
    stray.write_text(DEP1, encoding="utf-8")
    client = tmp / "work" / "Client.fj"
    client.write_text(CLIENT, encoding="utf-8")
    if via_symlink:
        os.symlink(root, tmp / "link")
        link = tmp / "link" / "Q" / "Dep.fj"
        dep_uri, dep_path = "file://" + str(link), str(link)
    else:
        dep_uri, dep_path = path_to_uri(dep), str(dep.resolve())
    return root, dep, stray, client, dep_uri, dep_path


def scenario(name, root_dir_name, via_symlink):
    # (1) An unsaved edit of the root's own file, under the URI the client opened it with, reaches
    #     its importer.
    tmp = pathlib.Path(tempfile.mkdtemp())
    try:
        root, dep, stray, client, dep_uri, dep_path = setup(tmp, root_dir_name, via_symlink)
        s = FeijoaLspSession(root_dir=str(root), fallback_dir=str(tmp / "work"), feijoa_bin=binary)
        try:
            if not s.check(str(client))["ok"]:
                failures.append(f"{name}: Client rejected before any edit")
            s._send_doc_and_wait_diags(dep_uri, dep_path, DEP1, speculative=False)
            diags, _, _ = s._send_doc_and_wait_diags(path_to_uri(client), str(client.resolve()), CLIENT + "\n", speculative=False)
            if not has_error(diags):
                failures.append(f"{name}: an unsaved edit of the root's own file did not reach its importer")
        finally:
            s.close()
    finally:
        shutil.rmtree(tmp)
    # (2) A stray copy, kept open simultaneously, neither replaces the root's Q.Dep nor hijacks
    #     hover/definition/completion, nor becomes its last good text when the root's buffer breaks.
    tmp = pathlib.Path(tempfile.mkdtemp())
    try:
        root, dep, stray, client, dep_uri, dep_path = setup(tmp, root_dir_name, via_symlink)
        s = FeijoaLspSession(root_dir=str(root), fallback_dir=str(tmp / "work"), feijoa_bin=binary)
        try:
            if not s.check(str(client))["ok"]:
                failures.append(f"{name}: Client rejected before any edit")
            s._send_doc_and_wait_diags(dep_uri, dep_path, DEP0, speculative=False)
            s._send_doc_and_wait_diags(path_to_uri(stray), str(stray.resolve()), DEP1, speculative=False)
            r = s.check(str(client), force=True)
            if not r["ok"]:
                failures.append(f"{name}: an open stray copy replaced the root's Q.Dep: {r['diagnostics']}")
            dloc = s.definition(str(client), 5, 19)["location"]
            if not dloc or pathlib.Path(dloc["file"]).resolve() != dep.resolve():
                failures.append(f"{name}: definition jumped to stray copy instead of root's Q.Dep: {dloc}")
            comp_labels = [it["label"] for it in s.complete(str(client), 5, 19)["items"]]
            if "strayOnly" in comp_labels or "v" not in comp_labels:
                failures.append(f"{name}: completion leaked stray symbols: {comp_labels}")
            s._send_doc_and_wait_diags(dep_uri, dep_path, BROKEN, speculative=False)
            client_uri = path_to_uri(client)
            diags, _, _ = s._send_doc_and_wait_diags(client_uri, str(client.resolve()), CLIENT + "\n", speculative=False)
            if has_error(diags):
                failures.append(f"{name}: a broken root buffer fell back to the stray copy's text: {diags}")
            raw_def = s._request("textDocument/definition", {"textDocument": {"uri": client_uri}, "position": {"line": 4, "character": 18}})
            if not isinstance(raw_def, dict) or pathlib.Path(uri_to_path(raw_def.get("uri", ""))).resolve() != dep.resolve():
                failures.append(f"{name}: broken root buffer definition fell back to stray URI: {raw_def}")
        finally:
            s.close()
    finally:
        shutil.rmtree(tmp)


scenario("root dir with a space", "root dir", via_symlink=False)
scenario("non-ASCII root dir", "café", via_symlink=False)
scenario("root opened through a symlink", "real", via_symlink=True)
for f in failures:
    print(f)
sys.exit(1 if failures else 0)
