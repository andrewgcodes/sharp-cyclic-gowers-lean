"""Check the four published selections or export every theorem from a combined build."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from replay import ROOT, environment, objects, pinned, stage

EXPORTER = "15f6055e299ad5b89345e533cc2192f4cc00f659"
NANODA = "7aa17cf6d5aca6a298db935f5a317076db2d1e25"
IMPORTS = {
    "cyclic-u3": ["U3Theorem11"],
    "cyclic-u4": ["Theorem11", "Theorem84", "FiniteCubes", "IntervalU4",
                  "UniversalCubes", "DescentSide"],
    "cyclic-sharp": ["SharpLower", "SharpProjection", "SharpTorus",
                     "SharpDescentOptimal", "SharpDescentQuantitative"],
    "cyclic-orders": (ROOT / "proofs/cyclic-orders/export-modules.txt").read_text().split(),
}


def digest(path):
    value = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def check_build(build):
    if objects(build) != json.loads((build / "replayed.json").read_text()):
        raise ValueError("Compiled files differ from the successful replay")
    with tempfile.TemporaryDirectory() as tmp:
        fresh = Path(tmp)
        stage(fresh)
        for source in [fresh / "modules.txt", *fresh.rglob("*.lean")]:
            target = build / source.relative_to(fresh)
            if target.read_bytes() != source.read_bytes():
                raise ValueError(f"Unexpected build source: {target}")
            if target.suffix == ".lean" and not target.with_suffix(".olean").is_file():
                raise ValueError(f"Missing compiled module for {target}")


def build_driver(checkout, dest):
    for source in [checkout / "Export.lean", checkout / "LICENSE",
                   ROOT / "ExportTheorems.lean", ROOT / "lean-toolchain"]:
        shutil.copyfile(source, dest / source.name)
    (dest / "lakefile.toml").write_text(
        'name = "proofaudit"\n[[lean_lib]]\nname = "Export"\n'
        '[[lean_exe]]\nname = "exportTheorems"\nroot = "ExportTheorems"\n'
        'supportInterpreter = true\n')
    subprocess.run(["lake", "build", "exportTheorems"], cwd=dest, check=True,
                   env=dict(os.environ, ELAN_TOOLCHAIN=(ROOT / "lean-toolchain").read_text().strip()))
    return dest / ".lake/build/bin/exportTheorems"


def verify(name, dest, env, checkout, nanoda, build):
    dest.mkdir()
    config = dest / "nanoda.json"
    export = dest / "check.ndjson"
    types = dest / "checked-types.txt"
    if name == "all-theorems":
        exporter = build_driver(checkout, dest)
        shutil.copyfile(build / "modules.txt", dest / "modules.txt")
        settings = json.loads((ROOT / "proofs/cyclic-orders/nanoda.json").read_text())
        settings["pp_declars"] = ["Cyclic.Gowers.U_pow"]
        config.write_text(json.dumps(settings, indent=2) + "\n")
        command = [exporter]
    else:
        exporter = checkout / ".lake/build/bin/lean4export"
        shutil.copyfile(ROOT / "proofs" / name / "nanoda.json", config)
        roots = json.loads(config.read_text())["pp_declars"]
        command = [exporter, *IMPORTS[name], "--", *roots]
    print(f"Exporting {name}", flush=True)
    with export.open("xb") as stream:
        subprocess.run(command, stdout=stream, cwd=dest, env=env, check=True)
    if name == "all-theorems":
        roots = (dest / "theorems.txt").read_text().splitlines()
        required = {r.split("\t")[0] for r in (ROOT / "Index.tsv").read_text().splitlines()
                    if r.split("\t")[1] == "theorem"}
        if not required.issubset(roots):
            raise ValueError(f"Missing indexed theorems: {required.difference(roots)}")
    types.touch(exist_ok=False)
    result = subprocess.run([nanoda, config.name], cwd=dest, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (dest / "nanoda.log").write_text(result.stdout)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    match = re.fullmatch(r"Checked (\d+) declarations with no errors", result.stdout.strip())
    if not match:
        raise ValueError(f"Unexpected Nanoda output for {name}")
    reference = "checked-types" if name == "cyclic-orders" else name
    record = {
        "project": name,
        "selected": len(roots),
        "declarations": int(match[1]),
        "exporter_sha256": digest(exporter),
        "replayed_manifest_sha256": digest(build / "replayed.json"),
        "nanoda_sha256": digest(nanoda),
        "lean4export": EXPORTER,
        "nanoda": NANODA,
        "export_exit": 0,
        "nanoda_exit": result.returncode,
        "nanoda_stdout": result.stdout.strip(),
        "sha256": {p.name: digest(p) for p in [config, export, types]},
    }
    if name == "all-theorems":
        for file in ["modules.txt", "theorems.txt", "ExportTheorems.lean"]:
            record["sha256"][file] = digest(dest / file)
    if name != "all-theorems" and types.read_bytes() != (ROOT / "verification" / (reference + ".txt")).read_bytes():
        raise ValueError(f"Different type listing for {name}. Compare {types} to the reference.")
    if name == "cyclic-orders":
        expected = json.loads((ROOT / "verification/receipt.json").read_text())
        if record["declarations"] != expected["declarations"]:
            raise ValueError("Unexpected all-orders declaration count")
        if record["sha256"][export.name] != expected[export.name]:
            raise ValueError("All-orders export differs from the published hash")

    if objects(build) != json.loads((build / "replayed.json").read_text()):
        raise ValueError("Compiled files changed during export")
    (dest / "result.json").write_text(json.dumps(record, indent=2) + "\n")
    print(f"{name}: {len(roots)} roots checked, export SHA-256 {record['sha256'][export.name]}",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("build", type=Path, help="Output from replay.py")
    parser.add_argument("exporter", type=Path, help="lean4export checkout")
    parser.add_argument("nanoda", type=Path, help="nanoda_lib checkout")
    parser.add_argument("output", type=Path, help="A new directory for proof exports")
    parser.add_argument("--project", choices=[*IMPORTS, "all-theorems"], help="Default: all four, in turn")
    args = parser.parse_args()
    subprocess.run([sys.executable, ROOT / "check.py"], check=True)
    env = environment(args.mathlib.resolve(), args.build.resolve())
    pinned(args.exporter, EXPORTER)
    pinned(args.nanoda, NANODA)
    check_build(args.build.resolve())
    nanoda = args.nanoda.resolve() / "target/release/nanoda_bin"
    out = args.output.resolve()
    if out.is_relative_to(ROOT / "proofs"):
        parser.error("Use an output directory outside proofs/")
    out.mkdir()
    for name in [args.project] if args.project else IMPORTS:
        verify(name, out / name, env, args.exporter.resolve(), nanoda, args.build.resolve())


if __name__ == "__main__":
    main()
