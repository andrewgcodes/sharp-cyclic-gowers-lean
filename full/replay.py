"""Build every source once, inspect its axioms and replay the combined imports."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ORDERS = runpy.run_path(str(ROOT / "proofs/cyclic-orders/replay.py"))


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
    pinned(mathlib, ORDERS["MATHLIB"])
    packages = json.loads((mathlib / "lake-manifest.json").read_text())["packages"]
    revisions = {p["name"]: p["rev"] for p in packages}
    paths = [out, mathlib / ".lake/build/lib/lean"]
    for name in ORDERS["PACKAGES"]:
        pkg = mathlib / ".lake/packages" / name
        pinned(pkg, revisions[name])
        paths.append(pkg / ".lake/build/lib/lean")
    for path in paths[1:]:
        if not path.is_dir():
            raise ValueError(f"Missing {path}. Run lake exe cache get in Mathlib.")
    return dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)),
                LEAN_SYSROOT=str(prefix), LEAN_NUM_THREADS="2")


def stage(out):
    sources = sorted((ROOT / "proofs").glob("*/*.lean"))
    if len({p.stem for p in sources}) != len(sources):
        raise ValueError("Duplicate project module names")
    ORDERS["prepare_pfr"](ROOT / "pfr.tar.gz", out)
    graph = ORDERS["dependencies"](out, [p.stem for p in sources])
    for p in sources:
        if p.read_bytes() != (out / p.name).read_bytes():
            raise ValueError(f"Staged bytes differ from {p}")
    staged = {".".join(p.relative_to(out).with_suffix("").parts) for p in out.rglob("*.lean")}
    if staged != set(graph):
        raise ValueError(f"Module inventory mismatch: {staged ^ set(graph)}")
    roots = sorted(set(graph).difference(*graph.values()))
    (out / "ReviewAll.lean").write_text("".join(f"import {m}\n" for m in roots))
    (out / "modules.txt").write_text("".join(f"{m}\n" for m in sorted(graph)))
    print(f"{len(sources)} project modules, {len(graph)-len(sources)} PFR modules, "
          f"{len(roots)} terminal imports", flush=True)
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path, help="Pinned Mathlib checkout with compiled cache")
    parser.add_argument("output", type=Path, help="A new directory outside proofs/")
    parser.add_argument("--jobs", type=int, default=2, help="Concurrent Lean processes")
    args = parser.parse_args()
    out = args.output.resolve()
    if args.jobs < 1 or out.is_relative_to(ROOT / "proofs"):
        parser.error("Choose positive --jobs and an output directory outside proofs/")
    subprocess.run([sys.executable, ROOT / "check.py"], cwd=ROOT, check=True)
    env = environment(args.mathlib.resolve(), out)
    bin_dir = Path(env["LEAN_SYSROOT"]) / "bin"
    out.mkdir()
    graph = stage(out)

    def compile_module(name):
        base = name.replace(".", "/")
        run([bin_dir / "lean", "-j2", "-DwarningAsError=true", "-o", base + ".olean",
             base + ".lean"], out, env, name + ".log")

    build(graph, args.jobs, compile_module)
    compile_module("ReviewAll")
    before = objects(out)
    inspect(out, env)
    print("Replaying the complete import closure in a fresh kernel", flush=True)
    text = run([bin_dir / "leanchecker", "-v", "--fresh", "ReviewAll"],
               out, env, "ReviewAll.fresh")
    if "replaying ReviewAll with --fresh" not in text.splitlines():
        raise RuntimeError("Missing replay confirmation")
    record_replay(out, before)
    print("Fresh kernel replay passed for ReviewAll", flush=True)


if __name__ == "__main__":
    main()
