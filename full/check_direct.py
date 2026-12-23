"""Check the three additional modules against a completed replay."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
from nanoda import check_build
from replay import ROOT, environment, run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("build", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    build = args.build.resolve()
    out = args.output.resolve()
    if out.is_relative_to(ROOT / "proofs") or out.is_relative_to(build):
        parser.error("Choose a new output path outside proofs and the original build")
    subprocess.run([sys.executable, ROOT / "check.py"], check=True)
    check_build(build)
    env = environment(args.mathlib.resolve(), build)
    out.mkdir()
    env["LEAN_PATH"] = str(out) + os.pathsep + env["LEAN_PATH"]
    bin_dir = Path(env["LEAN_SYSROOT"]) / "bin"
    checks = {
        "DirectRank": ["Orders.Return.rank_of_spectral_lines"],
        "CubeDual": ["Gowers.convolution_bound", "Gowers.convolution_affine", "Gowers.CubeBall.affine",
                     "Gowers.CubeBall.affine_bound"],
        "ReadTheorem": ["Orders.Review.constant_one", "Orders.Review.layer_compact", "Orders.Review.distinct_cosets",
                        "Orders.Review.sharp_dimension", "Orders.Review.sharp_exponent"],
    }
    for name, declarations in checks.items():
        shutil.copyfile(ROOT / f"{name}.lean", out / f"{name}.lean")
        text = run([bin_dir / "lean", "-j2", "-DwarningAsError=true", "-o", f"{name}.olean",
                    f"{name}.lean"], out, env, f"{name}.log")
        expected = " ".join(
            f"'Cyclic.{decl}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for decl in declarations
        )
        if " ".join(text.split()) != expected:
            raise ValueError(f"Unexpected axiom report in {out / (name + '.log')}")
        log = run([bin_dir / "leanchecker", "-v", name], out, env, f"{name}.replay")
        if f"replaying {name}" not in log.splitlines():
            raise RuntimeError(f"No kernel replay confirmation for {name}")
        print(text, end="")
        print(f"{name} kernel replay passed.")


if __name__ == "__main__":
    main()
