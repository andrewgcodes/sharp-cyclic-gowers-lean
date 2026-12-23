"""Build every source once, inspect its axioms and replay the combined imports."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import csv
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PACKAGES = "batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible".split()
EXPORTER = "15f6055e299ad5b89345e533cc2192f4cc00f659"
NANODA = "7aa17cf6d5aca6a298db935f5a317076db2d1e25"


def output(args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def pinned(path, revision):
    if output(["git", "rev-parse", "HEAD"], path) != revision:
        raise ValueError(f"Expected {revision} in {path}")
    if output(["git", "status", "--porcelain", "--untracked-files=no"], path):
        raise ValueError(f"Modified tracked files in {path}")


def environment(mathlib, out):
    version = output(["lean", "--version"])
    print(version, flush=True)
    if "version 4.33.1," not in version:
        raise ValueError("Expected Lean 4.33.1")
    prefix = Path(output(["lean", "--print-prefix"]))
    pinned(mathlib, MATHLIB)
    packages = json.loads((mathlib / "lake-manifest.json").read_text())["packages"]
    revisions = {p["name"]: p["rev"] for p in packages}
    paths = [out, mathlib / ".lake/build/lib/lean"]
    for name in PACKAGES:
        pkg = mathlib / ".lake/packages" / name
        pinned(pkg, revisions[name])
        paths.append(pkg / ".lake/build/lib/lean")
    for path in paths[1:]:
        if not path.is_dir():
            raise ValueError(f"Missing {path}. Run lake exe cache get in Mathlib.")
    return dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)),
                LEAN_SYSROOT=str(prefix), LEAN_NUM_THREADS="2")


def digest(path):
    value = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def inventory():
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        expected, name = line.split("  ", 1)
        if digest(ROOT / name) != expected:
            raise ValueError(f"Changed file: {name}")
    with (ROOT / "Sources.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    src = ROOT / "src"
    paths = {p.relative_to(src).as_posix() for p in src.rglob("*.lean")}
    if sorted(paths) != sorted(row["Source"] for row in rows):
        raise ValueError("Source inventory changed")
    modules = {}
    for row in rows:
        p = src / row["Source"]
        if digest(p) != row["SHA-256"]:
            raise ValueError(f"Source hash mismatch: {p}")
        modules[".".join(p.relative_to(src).with_suffix("").parts)] = p
    graph = {}
    for name, path in [*modules.items(), ("ReviewAll", ROOT / "ReviewAll.lean")]:
        imports = re.findall(r"^(?:(?:public|private|meta) )*import\s+(\S+)", path.read_text(), re.M)
        graph[name] = [m for m in imports if m in modules]
        for m in imports:
            if m not in modules and not m.startswith(("Mathlib.", "Lean.", "Batteries.", "Aesop.")):
                raise ValueError(f"Unknown dependency {m} of {name}")
    list(TopologicalSorter(graph).static_order())
    if set(graph).difference(*graph.values()) != {"ReviewAll"}:
        raise ValueError("Some sources are outside the review import closure")
    print(f"Checked hashes and imports for {len(modules)} source modules.", flush=True)
    return graph


def stage(out):
    graph = inventory()
    out.mkdir()
    shutil.copytree(ROOT / "src", out, dirs_exist_ok=True)
    # Only the build copy changes. The source in the distribution is upstream.
    weak = out / "PFR/WeakPFR.lean"
    src = weak.read_bytes()
    if src.count(b" := by volume_tac") != 4:
        raise ValueError("Unexpected PFR measure binders")
    weak.write_bytes(src.replace(b" := by volume_tac", b""))
    if digest(weak) != "a22f428f3d86550851f7d9252806614fba0f7b4e0511e9c8015f64ed924ecfbc":
        raise ValueError("Changed staged PFR theorem")
    shutil.copyfile(ROOT / "ReviewAll.lean", out / "ReviewAll.lean")
    (out / "modules.txt").write_text("".join(f"{m}\n" for m in sorted(graph) if m != "ReviewAll"))
    return graph


def build(graph, jobs, compile_module):
    order = TopologicalSorter(graph)
    order.prepare()
    completed = 0
    pending = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        try:
            while order.is_active():
                for name in order.get_ready():
                    pending[pool.submit(compile_module, name)] = name
                for task in wait(pending, return_when=FIRST_COMPLETED).done:
                    task.result()
                    order.done(pending.pop(task))
                    completed += 1
                    if completed % 50 == 0 or completed == len(graph):
                        print(f"Compiled {completed}/{len(graph)}", flush=True)
        finally:
            for task in pending:
                task.cancel()


def run(command, out, env, log):
    path = out / log
    with path.open("w") as file:
        result = subprocess.run(command, cwd=out, env=env, stdout=file, stderr=subprocess.STDOUT)
    text = path.read_text()
    if result.returncode or re.search(r"sorryAx|error:|warning:|leanchecker found a problem", text):
        raise RuntimeError(f"Check failed, exit {result.returncode}. See {path}\n{text[-4000:]}")
    return text


def objects(out):
    paths = [p for p in out.rglob("*") if p.is_file() and
             p.name.endswith((".olean", ".olean.private", ".olean.server", ".ir"))]
    return {str(p.relative_to(out)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(paths)}


def record_replay(out, before):
    if objects(out) != before:
        raise ValueError("Compiled files changed during replay")
    (out / "replayed.json").write_text(json.dumps(before, indent=2) + "\n")


def inspect(out, env):
    lean = Path(env["LEAN_SYSROOT"]) / "bin/lean"
    text = run([lean, "-j2", "-DwarningAsError=true", ROOT / "Inspect.lean"],
               out, env, "inspect.log")
    summary = text.splitlines()[-1]
    if not re.fullmatch(r"Checked \d+ constants including \d+ theorems in \d+ modules", summary):
        raise RuntimeError("Missing axiom check result")
    (out / "declarations.tsv").write_text(
        "Module\tLine\tDeclaration\tAxioms\n" + text[:text.rfind(summary)])
    print(summary, flush=True)


def verify(out, env):
    bin_dir = Path(env["LEAN_SYSROOT"]) / "bin"
    before = objects(out)
    inspect(out, env)
    print("Replaying the full import closure in a fresh kernel", flush=True)
    text = run([bin_dir / "leanchecker", "-v", "--fresh", "ReviewAll"],
               out, env, "ReviewAll.fresh")
    if "replaying ReviewAll with --fresh" not in text.splitlines():
        raise RuntimeError("Missing replay confirmation")
    record_replay(out, before)
    print("Fresh kernel replay passed for ReviewAll", flush=True)


def external(out, env, exporter, nanoda):
    pinned(exporter, EXPORTER)
    pinned(nanoda, NANODA)
    exe = exporter / ".lake/build/bin/lean4export"
    checker = nanoda / "target/release/nanoda_bin"
    if objects(out) != json.loads((out / "replayed.json").read_text()):
        raise ValueError("Compiled files changed since replay")
    dest = out / "export"
    dest.mkdir()
    shutil.copyfile(ROOT / "nanoda.json", dest / "nanoda.json")
    names = json.loads((dest / "nanoda.json").read_text())["pp_declars"]
    with (dest / "check.ndjson").open("xb") as stream:
        subprocess.run([exe, "ReviewAll", "--", *names], stdout=stream, cwd=dest, env=env, check=True)
    (dest / "checked-types.txt").touch(exist_ok=False)
    text = run([checker, "nanoda.json"], dest, env, "nanoda.log")
    if not re.fullmatch(r"Checked [0-9]+ declarations with no errors", text.strip()):
        raise ValueError(text)
    print(text, end="", flush=True)
    for file in ["check.ndjson", "checked-types.txt"]:
        print(file, digest(dest / file), flush=True)
    reference = ROOT / "verification" / "result.json"
    if reference.exists():
        expected = json.loads(reference.read_text())
        for file in ["check.ndjson", "checked-types.txt", "nanoda.json"]:
            if digest(dest / file) != expected["sha256"][file]:
                raise ValueError(f"Different export artifact: {file}")
        if text.strip() != expected["nanoda_stdout"]:
            raise ValueError("Nonmatching checker result")
        print("Export, types, config and checker output match the reference.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path, nargs="?")
    parser.add_argument("output", type=Path, nargs="?")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--export", type=Path, nargs=2, metavar=("LEAN4EXPORT", "NANODA"))
    args = parser.parse_args()
    if args.mathlib is None and args.output is None and not args.export:
        inventory()
        return
    if not args.mathlib or not args.output or args.jobs < 1:
        parser.error("Supply the Mathlib and output directories and a positive job count")
    out = args.output.resolve()
    if out.is_relative_to(ROOT / "src"):
        parser.error("Use an output directory outside src")
    env = environment(args.mathlib.resolve(), out)
    if args.export:
        inventory()
        external(out, env, *(path.resolve() for path in args.export))
        return
    graph = stage(out)

    def compile_module(name):
        base = name.replace(".", "/")
        run([Path(env["LEAN_SYSROOT"]) / "bin/lean", "-j2", "-DwarningAsError=true",
             "-o", base + ".olean", base + ".lean"], out, env, name + ".log")

    build(graph, args.jobs, compile_module)
    verify(out, env)


if __name__ == "__main__":
    main()
