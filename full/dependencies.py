"""Follow a reference between any two named declarations in the original proof trees."""
import argparse
import csv
from collections import defaultdict, deque
import gzip
import json
from pathlib import Path
import subprocess
import sys

BASE = Path(__file__).resolve().parent
AUDIT = BASE / "verification" / "replay"


def inventory(stream):
    refs, occurrences, kinds, counts = defaultdict(set), defaultdict(set), {}, defaultdict(lambda: [0, 0])
    for line in stream:
        module, number, kind, name, *children = json.loads(line)
        if kind not in {"thm", "decl"} or kinds.setdefault(name, kind) != kind:
            raise ValueError(f"Conflicting or unexpected kind for {name}")
        counts[module][0] += 1
        counts[module][1] += int(kind == "thm")
        refs[name].update(children)
        occurrences[name].add((module, int(number)))
    if any(v not in refs for successors in refs.values() for v in successors):
        raise ValueError("Reference to an absent project or PFR name")
    return dict(refs), dict(occurrences), kinds, dict(counts)


def stored():
    with gzip.open(AUDIT / "references.jsonl.gz", "rt", encoding="utf-8") as stream:
        return inventory(stream)


def paths(edges, name, until=None):
    parent = {name: None}
    queue = deque([name])
    while queue:
        node = queue.popleft()
        if node == until:
            break
        for dep in sorted(edges[node]):
            if dep not in parent:
                parent[dep] = node
                queue.append(dep)
    return parent


def rows(path):
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def validate(graph, theorem_names):
    edges, owners, kinds, counts = graph
    if {k for k, v in kinds.items() if v == "thm"} != set(theorem_names):
        raise ValueError("The theorem list and the reference graph differ")
    modules = rows(AUDIT / "audited.tsv")
    if set(counts) - {m["Module"] for m in modules}:
        raise ValueError("Reference graph contains an unknown module")
    for entry in modules:
        want = [int(entry[k]) for k in ("Declarations", "Theorems")]
        if counts.get(entry["Module"], [0, 0]) != want:
            raise ValueError(f'Declaration inventory mismatch in {entry["Module"]}')
    sources = {m["Module"]: m["Source"] for m in modules}
    for row in rows(BASE / "Index.tsv"):
        if row["Kind"] == "axiom":
            continue
        name = row["Declaration"]
        matches = {(sources[m], line) for m, line in owners[name]}
        if (row["Source"], int(row["Source line"])) not in matches:
            raise ValueError(f"Source location differs for {name}")
        if (row["Kind"] == "theorem") != (kinds[name] == "thm"):
            raise ValueError(f"Declaration kind differs for {name}")
    data = rows(AUDIT / "reachable.tsv")
    if [x["Declaration"] for x in data] != [x["Declaration"] for x in rows(BASE / "Highlights.tsv")]:
        raise ValueError("Dependency table and highlights differ")
    for row in data:
        key = row["Declaration"]
        nodes = paths(edges, key)
        mods = {m for n in nodes for m, _ in owners[n]}
        if len(nodes) != int(row["Referenced project and PFR names"]) or len(mods) != int(row["Source modules represented"]):
            raise ValueError(f"Dependency counts differ for {key}")
        for target in list(row)[3:]:
            if target not in edges or row[target] != ("yes" if target in nodes else "no"):
                raise ValueError(f"Dependency mismatch for {key} and {target}")
    print(f"Checked {len(edges):,} distinct declaration names and {len(data)} highlighted dependency sets.")


def compare(graph, mathlib, build):
    sys.dont_write_bytecode = True
    from nanoda import check_build
    from replay import environment

    build = build.resolve()
    check_build(build)
    env = environment(mathlib.resolve(), build)
    exe = Path(env["LEAN_SYSROOT"]) / "bin" / "lean"
    raw = subprocess.check_output([exe, "-j2", "-DwarningAsError=true", BASE / "Trace.lean"],
                                  cwd=build, env=env, text=True)
    if graph != inventory(raw.splitlines()):
        raise ValueError("The compiled reference graph differs from the supplied graph")
    print("Compiled declaration names, source locations and references agree.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("start", nargs="?", help="Full name of the starting declaration")
    parser.add_argument("target", nargs="?", help="Show a shortest path to this declaration")
    parser.add_argument("--check", action="store_true", help="Check the saved reference tables")
    parser.add_argument("--compare-build", type=Path, nargs=2, metavar=("MATHLIB", "BUILD"),
                        help="Recompute references from a completed source build")
    args = parser.parse_args()
    graph = stored()
    edges, owners, _, _ = graph
    if args.check:
        validate(graph, (AUDIT / "all-theorems" / "theorems.txt").read_text().splitlines())
    if args.compare_build:
        compare(graph, *args.compare_build)
    if not args.start:
        if not (args.check or args.compare_build):
            parser.print_help()
        return
    for name in (args.start, args.target):
        if name and name not in edges:
            parser.error(f"Unknown declaration {name}. Use the full Lean name.")
    source = {r["Module"]: r["Source"] for r in rows(AUDIT / "audited.tsv")}

    def show(node):
        locs = sorted(owners[node])
        files = [source[m] + (f":{ln}" if ln and len(locs) == 1 else "") for m, ln in locs]
        print(node, "  ", ", ".join(files))

    parent = paths(edges, args.start, args.target)
    if args.target:
        if args.target not in parent:
            print("No path in the project and PFR references.")
            return
        seq, current = [], args.target
        while current is not None:
            seq.append(current)
            current = parent[current]
        for n in reversed(seq):
            show(n)
    else:
        show(args.start)
        print(f"{len(parent):,} reachable project and PFR names including the start.")
        print("Direct references")
        for n in sorted(edges[args.start]):
            show(n)


if __name__ == "__main__":
    main()
