"""Check the supplement against its inventories. This does not execute Lean."""
import csv
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
V = Path("verification")
PROOFS = Path("proofs")
PROJECTS = ("cyclic-u3", "cyclic-u4", "cyclic-sharp", "cyclic-orders")
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def require(ok, message):
    if not ok:
        raise ValueError(str(message))


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def manifest(path):
    entries = {}
    for line in Path(path).read_text().splitlines():
        sha, name = line.split("  ", 1)
        p = Path(name)
        require(re.fullmatch("[0-9a-f]{64}", sha) and not p.is_absolute()
                and ".." not in p.parts and p not in entries, f"Bad entry in {path}: {line}")
        entries[p] = sha
    return entries


def read(path):
    return json.loads(path.read_text())


def snapshot(path):
    # Only the four reader guides have changed in the historical project trees.
    if path.name == "README.md":
        return V / "readmes" / (path.parent.name + ".txt")
    return path


def check_files():
    current = manifest("SHA256SUMS")
    for p, sha in current.items():
        require(not p.is_symlink() and digest(p) == sha, f"Checksum mismatch: {p}")
    original = manifest(V / "original-source-files.sha256")
    installed = manifest("source-files.sha256")
    require(installed.keys() == original.keys(), "Project inventory changed")
    files = {p for p in PROOFS.rglob("*") if p.is_file()
             and "__pycache__" not in p.parts and not p.name.startswith(".")}
    require(files == set(original), f"Unexpected or missing proof files: {files ^ set(original)}")
    for p, sha in original.items():
        require(current.get(p) == installed[p], f"Current source mismatch: {p}")
        require(digest(snapshot(p)) == sha, f"Original source mismatch: {p}")
    for p in V.rglob("*"):
        if p.is_file() and not p.name.startswith("."):
            require(p in current, f"Unlisted verification file: {p}")
    old = manifest(V / "o495.sha256")
    for n in range(496, 504):
        folder = V / f"o{n}"
        for p, sha in manifest(folder / "passed.sha").items():
            lines = (folder / p.with_suffix(".log")).read_text().splitlines()
            require(f"replaying {p.stem}" in lines and
                    not any(re.search(r"sorryAx|error:|warning:|found a problem", l) for l in lines),
                    f"Unexpected historical log: {p}")
            old[PROOFS / "cyclic-orders" / p] = sha
    lean = {p: h for p, h in original.items() if p.suffix == ".lean"}
    require(lean == {p: h for p, h in old.items() if p.suffix == ".lean"}, "Checkpoint comparison")
    print(f"Verified {len(lean):,} Lean sources against the snapshot and checkpoint inventories.")


def git_object(kind, data):
    header = f"{kind} {len(data)}\0".encode()
    return hashlib.sha1(header + data, usedforsecurity=False).digest()


def original_tree(base):
    # Each deposited project is a flat directory of regular, non-executable files.
    entries = [b"100644 " + p.name.encode() + b"\0" + git_object("blob", snapshot(p).read_bytes())
               for p in sorted(base.iterdir()) if p.is_file() and not p.name.startswith(".")]
    return git_object("tree", b"".join(entries)).hex()


def check_records():
    bindings = read(V / "verification-binding.json")
    receipt = read(V / "receipt.json")
    archive = read(V / "archive-binding.json")
    incremental = read(V / "incremental.json")
    orders = PROOFS / "cyclic-orders"
    for project in PROJECTS:
        base = PROOFS / project
        require(original_tree(base) == archive["source_trees"][str(base)], f"Git tree mismatch: {base}")
    for p, key in [(orders / "nanoda.json", "checked_config"),
                   (orders / "export-modules.txt", "export_module_list"),
                   (V / "receipt.json", "nanoda_receipt"), (V / "incremental.json", "incremental_receipt")]:
        require(digest(p) == bindings[key + "_sha256"], p)
    require(read(V / "verified-config.json") == read(orders / "nanoda.json"), "Config content")
    require(receipt["commit"] == archive["commit"] == incremental["commit"] == bindings["commit"],
            "Snapshot revisions differ")
    require(receipt["proof_tree"] == bindings["tree"] == incremental["orders_tree"]
            == archive["source_trees"][str(orders)], "Orders tree mismatch")
    require(digest(V / "archive-binding.json") == incremental["archive_binding_sha256"], "Archive")
    require(digest(V / "o503/passed.sha") == incremental["manifest_sha256"], "Final checkpoint")
    require(receipt["checked-types.txt"] == digest(V / "checked-types.txt"), "Orders types")
    require(receipt["export_roots"] == (orders / "export-modules.txt").read_text().split(), "Imports")
    require(receipt["only_axioms"] == AXIOMS and receipt["errors"] == 0, "Recorded axiom policy")
    require(receipt["selected"] == len(read(orders / "nanoda.json")["pp_declars"]), "Selection")
    require(receipt["modules"] == len(list(orders.glob("*.lean"))), "Orders module count")
    for p, sha in manifest(V / "BINDINGS.sha256").items():
        actual = {Path("source-files.sha256"): V / "original-source-files.sha256",
                  Path("incremental/receipt.json"): V / "incremental.json"}.get(p, V / p)
        require(digest(actual) == sha, actual)


def check_indexes():
    expected = []
    for name in PROJECTS:
        config = read(PROOFS / name / "nanoda.json")
        require(config["permitted_axioms"] == AXIOMS and config["unpermitted_axiom_hard_error"],
                f"Unexpected axiom policy: {name}")
        listing = V / ("checked-types.txt" if name == "cyclic-orders" else name + ".txt")
        rows = []
        for number, line in enumerate(listing.read_text().splitlines(), 1):
            if line.startswith(("def ", "theorem ", "axiom ")):
                kind, decl = line.split()[:2]
                rows.append((decl, kind, str(listing), str(number)))
        require([r[0] for r in rows if r[1] != "axiom"] == config["pp_declars"], listing)
        require([r[0].split(".{")[0] for r in rows if r[1] == "axiom"]
                == ["propext", "Quot.sound", "Classical.choice"], listing)
        expected.extend(rows)
    with open("Index.tsv") as f:
        index = list(csv.DictReader(f, delimiter="\t"))
    require(sorted(expected) == sorted((r["Declaration"], r["Kind"], r["Type listing"], r["Line"])
                                       for r in index), "Index and type listings differ")
    for row in index:
        if row["Kind"] == "axiom":
            require(not row["Source"] and not row["Source line"], row)
            continue
        path, line = Path(row["Source"]), int(row["Source line"])
        require(path.parent.parent == PROOFS and path.suffix == ".lean", row)
        lines = path.read_text().splitlines()
        require(1 <= line <= len(lines) and row["Declaration"].split(".")[-1] in lines[line - 1], row)
    entries = {(decl, listing, line) for decl, _, listing, line in expected}
    with open("Highlights.tsv") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            require((row["Declaration"], row["Type listing"], row["Line"]) in entries, row)
            source = Path(row["Source"])
            lines = source.read_text().splitlines()
            number = int(row["Source line"])
            require(1 <= number <= len(lines), row)
            words = lines[number - 1].split()
            require(words[0] in ("theorem", "lemma") and
                    row["Declaration"].endswith("." + words[1]), row)
    print(f"Verified {len(expected):,} index rows against the four type listings.")


def check_replay_records():
    folder = V / "replay"
    result = read(folder / "result.json")
    require(result["allowed_axioms"] == AXIOMS, "Axiom policy")
    for key in ("compile_exit", "inspector_exit", "kernel_exit"):
        require(result[key] == 0, key)
    for name, sha in result["sha256"].items():
        require(digest(folder / name) == sha, name)
    require((folder / "ReviewAll.fresh").read_text().strip() == "replaying ReviewAll with --fresh",
            "Fresh replay log")
    require(result["kernel_command"] == "leanchecker -v --fresh ReviewAll", "Kernel command")
    require((folder / "inspect.log").read_text().strip() == result["declaration_inventory"],
            "Inspector output")
    require(len((folder / "alternate-proofs.tsv").read_text().splitlines()) ==
            result["alternate_proofs_checked"] + 1, "Alternate proofs")
    for name, sha in result["additional_modules"].items():
        require(digest(name + ".lean") == sha, name)
        require((folder / "additional" / (name + ".replay")).read_text().strip() ==
                f"replaying {name}", name)
    sources = {p.stem: (p, digest(p)) for p in PROOFS.glob("*/*.lean")}
    require(len(sources) == result["project_sources"], "Project source count")
    pfr = manifest(PROOFS / "cyclic-u4/weak-pfr.txt")
    require(len(pfr) == result["pfr_sources"], "PFR count")
    for p, sha in pfr.items():
        sources[".".join(p.with_suffix("").parts)] = p, sha
    with (folder / "audited.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    require([r["Module"] for r in rows] == sorted(sources) ==
            (folder / "modules.txt").read_text().splitlines(), "Source and replay inventories differ")
    for r in rows:
        require((Path(r["Source"]), r["Staged SHA-256"]) == sources[r["Module"]], r["Module"])
    require(sum(int(r["Theorems"]) for r in rows) >= result["distinct_theorem_names"],
            "Theorem accounting")
    with open("Index.tsv") as f:
        selected = list(csv.DictReader(f, delimiter="\t"))
    printed = {r["Declaration"] for r in selected if r["Kind"] == "theorem"}
    full = folder / "all-theorems"
    names = (full / "theorems.txt").read_text().splitlines()
    require(len(names) == len(set(names)) == result["distinct_theorem_names"], "Root count")
    require(printed.issubset(names), "Published theorem missing from the full selection")
    for project in (*PROJECTS, "all-theorems"):
        out = folder / project
        run = read(out / "result.json")
        require(run["export_exit"] == run["nanoda_exit"] == 0, project)
        require(run["replayed_manifest_sha256"] == result["combined_object_manifest_sha256"], project)
        message = f'Checked {run["declarations"]} declarations with no errors'
        require((out / "nanoda.log").read_text().strip() == run["nanoda_stdout"] == message, project)
        require(run["export_inventory"]["declarations"] == run["declarations"], project)
        require(sorted(run["axiom_names_in_export"]) == sorted(AXIOMS), project)
        config = out / "nanoda.json" if project == "all-theorems" else PROOFS / project / "nanoda.json"
        types = V / ("checked-types.txt" if project == "cyclic-orders" else project + ".txt")
        if project == "all-theorems":
            types = out / "checked-types.txt"
            for name, path in [("theorems.txt", out / "theorems.txt"), ("modules.txt", folder / "modules.txt"),
                               ("ExportTheorems.lean", ROOT / "ExportTheorems.lean")]:
                require(run["sha256"][name] == digest(path), path)
        if project == "cyclic-orders":
            require(run["sha256"]["check.ndjson"] == read(V / "receipt.json")["check.ndjson"],
                    "Published all-orders export hash")
        require(run["selected"] == (len(names) if project == "all-theorems" else
                                    len(read(config)["pp_declars"])), project)
        require(run["sha256"]["nanoda.json"] == digest(config), config)
        require(run["sha256"]["checked-types.txt"] == digest(types), types)
    from dependencies import stored, validate
    graph = stored()
    require(len(graph[0]) == result["distinct_constant_names"], "Reference graph declaration count")
    validate(graph, names)
    print("Replay records agree with the staged sources, theorem list, type listings and logs.")


def check_projects():
    for name in PROJECTS:
        base = PROOFS / name
        api = runpy.run_path(str(base / "replay.py"))
        modules = (base / "modules.txt").read_text().split()
        require(sorted(modules) == sorted(p.stem for p in base.glob("*.lean")), name)
        with tempfile.TemporaryDirectory() as tmp:
            api["prepare_pfr"](Path("pfr.tar.gz"), Path(tmp))
            graph = api["dependencies"](Path(tmp), modules)
            list(graphlib.TopologicalSorter(graph).static_order())
            print(f"{name}: {len(modules)} local modules, {len(graph)} with source dependencies")


if __name__ == "__main__":
    os.chdir(ROOT)
    sys.dont_write_bytecode = True
    check_files()
    check_records()
    check_indexes()
    check_projects()
    check_replay_records()
    print("Inventory checks passed. Use replay.py for Lean and nanoda.py for the separate checker.")
