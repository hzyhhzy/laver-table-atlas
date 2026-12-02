"""Elaborate and kernel-replay the two row-threshold modules."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ATLAS = HERE.parents[1]
THEOREM = "Gamma11.Row17.q17_four_gt_threefold"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, required=True)
    parser.add_argument("--mathlib", type=Path, required=True, help="prebuilt Mathlib checkout")
    parser.add_argument("--packages", type=Path, help="Mathlib's Lake package directory")
    parser.add_argument("--extra-lib", type=Path, action="append", default=[],
                        help="additional compiled library directory, e.g. for a custom endpoint build")
    args = parser.parse_args()
    lean_bin = args.lean_bin.resolve()
    mathlib = args.mathlib.resolve()
    packages = args.packages.resolve() if args.packages else mathlib / ".lake/packages"
    suffix = ".exe" if os.name == "nt" else ""
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_NAT_MAX_SIZE="201326592")
    with tempfile.TemporaryDirectory(prefix="laver-atlas-row17-") as temp:
        objects = Path(temp)
        libs = [objects, *[p.resolve() for p in args.extra_lib],
                ATLAS / "exact-values/j11-gamma3/.build/lib",
                ATLAS / "laver_table_lower_bounds/lean/.build/lean",
                mathlib / ".lake/build/lib/lean",
                *sorted(packages.glob("*/.lake/build/lib/lean"))]
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in libs if p.is_dir())
        for module in ("RowPeriodThreshold", "Row17"):
            command = [lean_bin / ("lean" + suffix), "-j1", "-M", "2400", "-DwarningAsError=true",
                       "-R", HERE, "-o", objects / (module + ".olean"), HERE / (module + ".lean")]
            result = subprocess.run(command, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True, encoding="utf-8")
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            if module == "Row17":
                report = re.search(re.escape(f"'{THEOREM}' depends on axioms:")
                                   + r"\s*\[([^\]]*)\]", result.stdout)
                if not report or set(report[1].split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
                    raise RuntimeError("Unexpected theorem axiom report")
            subprocess.run([lean_bin / ("leanchecker" + suffix), "-v", module],
                           cwd=objects, env=env, check=True)


if __name__ == "__main__":
    main()
