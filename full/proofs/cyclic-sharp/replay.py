"""Rebuild and kernel-check the sharp Fourier rank, projection and cyclic transfer proofs in a new directory."""
import argparse
import concurrent.futures as futures
import graphlib
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
LIBRARY = HERE.parent / "cyclic-u4"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PFR = "7d6404b79b11b1a89dd1b6f997a10b14c208c4ed"
PACKAGES = "batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible".split()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def prepare_pfr(archive_path, dest):
    with tarfile.open(archive_path, "r:gz") as archive:
        for line in (LIBRARY / "weak-pfr.txt").read_text().splitlines():
            digest, name = line.split("  ", 1)
            entry = archive.getmember(f"pfr-{PFR}/{name}")
            if not entry.isfile():
                raise ValueError(name)
            data = archive.extractfile(entry).read()
            if name == "PFR/WeakPFR.lean":
                # Give the measures explicitly, as in the later upstream version.
                default = b" := by volume_tac"
                if data.count(default) != 4:
                    raise ValueError("Unexpected measure binders")
                data = data.replace(default, b"")
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f"Source hash mismatch for {name}")
            target = dest / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)


def dependencies(dest, roots):
    graph = {}
    def visit(module):
        if module in graph or module.startswith(("Mathlib.", "Lean.", "Batteries.", "Aesop.")):
            return
        if not re.fullmatch(r"\w+(?:\.\w+)*", module):
            raise ValueError(module)
        rel = Path(module.replace(".", "/") + ".lean")
        if not module.startswith("PFR."):
            source = HERE if module.startswith("Sharp") else (HERE.parent / "cyclic-u3" if module.startswith("U3") else LIBRARY)
            shutil.copyfile(source / rel, dest / rel)
        names = re.findall(r"^(?:(?:public|private|meta) )*import\s+(\S+)", (dest / rel).read_text(), re.M)
        graph[module] = []
        for name in names:
            visit(name)
            if name in graph:
                graph[module].append(name)
    for root in roots:
        visit(root)
    return graph


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path, help="Pinned Mathlib checkout with compiled dependencies")
    parser.add_argument("output", type=Path, help="New directory for all build products")
    parser.add_argument("--pfr", type=Path, required=True, help="Pinned teorth/pfr source tarball")
    parser.add_argument("--jobs", type=int, default=2, help="Number of concurrent modules")
    args = parser.parse_args()
    mathlib, out = args.mathlib.resolve(), args.output.resolve()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise SystemExit(version)
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib, text=True).strip() != MATHLIB:
        raise SystemExit("Unexpected Mathlib revision")
    sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    lean, checker = sysroot / "bin/lean", sysroot / "bin/leanchecker"
    packages = [mathlib] + [mathlib / ".lake/packages" / name for name in PACKAGES]
    paths = [out] + [p / ".lake/build/lib/lean" for p in packages]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_SYSROOT=str(sysroot),
               LEAN_NUM_THREADS="2")
    out.mkdir()
    roots = ["SharpTorus", "SharpDescentOptimal", "SharpProjection", "SharpDirect", "SharpLower"]
    prepare_pfr(args.pfr, out)
    modules = (HERE / "modules.txt").read_text().split()
    graph = dependencies(out, modules)
    if set(modules) != {p.stem for p in HERE.glob("*.lean")} or set(modules) != {m for m in graph if m.startswith("Sharp")}:
        raise ValueError("Module list does not match project sources")
    print(version, len(graph), "modules", flush=True)

    def run(command, log):
        subprocess.run(command, env=env, cwd=out, stdout=log, stderr=subprocess.STDOUT, check=True)

    def verify(module):
        file = module.replace(".", "/")
        path = out / (module + ".log")
        try:
            with path.open("w") as log:
                run([lean, "-j2", "-DwarningAsError=true", "-o", file + ".olean", file + ".lean"], log)
                run([checker, "-v", module], log)
        except subprocess.CalledProcessError:
            print(path.read_text()[-4000:], flush=True)
            raise
        text = path.read_text()
        if f"replaying {module}" not in text or re.search("sorryAx|error:|warning:", text):
            raise ValueError(path)
        reports = re.findall(r"depends on axioms: \[(.*?)\]", text, re.S)
        if any(set(names.split(", ")) - AXIOMS for names in reports):
            raise ValueError(path)
        return len(reports)

    order = graphlib.TopologicalSorter(graph)
    order.prepare()
    count, completed, pending = 0, 0, {}
    with futures.ThreadPoolExecutor(max_workers=args.jobs) as executor:
        while order.is_active():
            for name in order.get_ready():
                pending[executor.submit(verify, name)] = name
            for task in futures.wait(pending, return_when=futures.FIRST_COMPLETED).done:
                count += task.result()
                order.done(pending.pop(task))
                completed += 1
                if completed % 25 == 0:
                    print(completed, "modules checked", flush=True)
    print(completed, "modules checked,", count, "axiom reports", flush=True)
    for name in roots:
        print((out / (name + ".log")).read_text(), flush=True)
        with (out / (name + ".fresh")).open("w") as log:
            run([checker, "-v", "--fresh", name], log)
        print("Fresh kernel replay passed for", name, flush=True)


if __name__ == "__main__":
    main()
