"""Rebuild the period theorem and replay the final modules with leanchecker."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from urllib.request import urlopen
from zipfile import ZipFile

from controlled_sources import refine_source


HERE = Path(__file__).resolve().parent
ATLAS = HERE.parents[1] / "laver_table_lower_bounds" / "lean"
DEFAULT_BUILD = HERE / ".build"
REV = "fd800eccc0d345f9d23dddbe86781d92c0de86b0"
ARCHIVE_HASH = "7e03bfafe7119c1bcaab0e44d834a728fc14741c9e0fcee27ed9ccad4ca411be"
IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+([\w.]+)", re.MULTILINE)
TARGET = "OrdinaryPeriodUnprovable"
REPLAY = ("SearchLanguage", "FiniteSearch", "Residues", "TableSyntax",
          "SubtableExistence", "PeriodCertificate", "DiagonalObstruction", TARGET)
MATH_SOURCES = {
    "Mathlib.Algebra.Group.ModEq", "Mathlib.Data.Nat.ChineseRemainder",
    "Mathlib.Data.Nat.GCD.BigOperators", "Mathlib.Data.Nat.ModEq",
    "Mathlib.Logic.Godel.GodelBetaFunction",
}


def module_path(name, suffix):
    return Path(*name.split(".")).with_suffix(suffix)


def archive_path(given, build):
    path = given or build / f"z2_eq_bm4-{REV}.zip"
    if not given and not path.exists():
        url = f"https://codeload.github.com/apgoucher/z2_eq_bm4/zip/{REV}"
        print(f"Downloading {url}", flush=True)
        with tempfile.TemporaryFile() as tmp, urlopen(url, timeout=120) as response:
            shutil.copyfileobj(response, tmp)
            tmp.seek(0)
            data = tmp.read()
        if sha256(data).hexdigest() != ARCHIVE_HASH:
            raise ValueError("Downloaded compiler archive has an unexpected SHA-256")
        path.write_bytes(data)
    if sha256(path.read_bytes()).hexdigest() != ARCHIVE_HASH:
        raise ValueError(f"Unexpected compiler archive SHA-256: {path}")
    return path


def sources(archive, mathlib, source_root):
    """Materialize the import closure, reading the finite-table side from this checkout."""
    graph, external = {}, set()

    def load(name):
        rel = module_path(name, ".lean")
        if name.startswith("Z2BM4."):
            original = archive.read(f"z2_eq_bm4-{REV}/{rel.as_posix()}").decode("utf-8")
            return refine_source(HERE, name, original)
        if name.startswith("SearchMath."):
            source = name.replace("SearchMath.", "Mathlib.", 1)
            if source not in MATH_SOURCES:
                raise ValueError(f"Unknown mathlib supplement: {source}")
            raw = (mathlib / module_path(source, ".lean")).read_text(encoding="utf-8")
            return IMPORT.sub(lambda m: m[0].replace("Mathlib.", "SearchMath.", 1)
                              if m[1] in MATH_SOURCES else m[0], raw)
        if name.startswith(("AtlasBMS.", "LaverLowerBounds.")):
            path = ATLAS / (Path("YesMetaZFC", *rel.parts[1:])
                            if name.startswith("AtlasBMS.") else rel)
            return path.read_text(encoding="utf-8").replace("YesMetaZFC", "AtlasBMS")
        if (HERE / rel).is_file():
            return (HERE / rel).read_text(encoding="utf-8")
        return None

    def visit(name):
        if name in graph or name in external:
            return
        code = load(name)
        if code is None:
            if not name.startswith(("Mathlib.", "Init.", "Lean.", "Std.")) and name not in {"Init", "Lean", "Std"}:
                raise ValueError(f"Unresolved proof source: {name}")
            external.add(name)
            return
        path = source_root / module_path(name, ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        if not path.exists() or path.read_text(encoding="utf-8") != code:
            with path.open("w", encoding="utf-8", newline="\n") as out:
                out.write(code)
        deps = set(IMPORT.findall(code))
        graph[name] = deps
        for dep in sorted(deps):
            visit(dep)

    visit(TARGET)
    return {k: v - external for k, v in graph.items()}, sorted(external)


def check_modules(graph, lean, env, jobs, source_root, object_root):
    # Every invocation re-elaborates the entire proof from source.
    order = TopologicalSorter(graph)
    order.prepare()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        active = {}

        def check(name):
            src = source_root / module_path(name, ".lean")
            out = object_root / module_path(name, ".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            memory = "3500" if name == "Z2BM4.Converse.DiagramFormula" else "1400"
            command = [lean, "-j", "1", "-M", memory, "-R", source_root, "-o", out, src]
            run = subprocess.run(command, cwd=source_root, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            if run.returncode or "declaration uses 'sorry'" in run.stdout:
                raise RuntimeError(f"{name} failed\n{run.stdout}")
            if name == TARGET:
                print(run.stdout.rstrip(), flush=True)
                for theorem in ("Z2_not_prove_first_row_periods_unbounded",
                                "Z2_not_prove_first_row_nonzero_columns",
                                "Z2_not_prove_first_row_periods_strictly_unbounded",
                                "PeriodCertificate.literal_standard_iff"):
                    line = f"'LaverZ2.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    if line not in run.stdout:
                        raise RuntimeError(f"Unexpected axiom report for {theorem}")

        while order.is_active():
            for name in sorted(order.get_ready()):
                active[pool.submit(check, name)] = name
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in finished:
                future.result()
                name = active.pop(future)
                order.done(name)
                print(f"checked {name}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    parser.add_argument("--build-dir", type=Path, default=DEFAULT_BUILD,
                        help="location for the generated sources and Lean objects")
    parser.add_argument("--upstream-archive", type=Path, help="use a local copy of the pinned zip")
    parser.add_argument("--lean-bin", type=Path, help="directory containing lean and leanchecker")
    parser.add_argument("--mathlib", type=Path, help="existing built mathlib checkout at the pinned revision")
    parser.add_argument("--packages", type=Path, help="existing Lake transitive package directory")
    args = parser.parse_args()
    binary = ".exe" if os.name == "nt" else ""
    if args.lean_bin:
        bindir = args.lean_bin.resolve()
    else:
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=HERE, text=True).strip()
        bindir = Path(prefix) / "bin"
    lean, lake = bindir / ("lean" + binary), bindir / ("lake" + binary)
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(r"\bversion 4\.33\.1(?:,|\s)", version):
        raise ValueError(f"Expected Lean 4.33.1, found {version}")
    print(version, flush=True)
    build = args.build_dir.resolve()
    source_root, object_root = build / "src", build / "lib"
    packages = (args.packages or HERE / ".lake" / "packages").resolve()
    mathlib = (args.mathlib or packages / "mathlib").resolve()
    build.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_SYSROOT=str(bindir.parent), LEAN_NUM_THREADS="1",
               PATH=str(bindir) + os.pathsep + os.environ.get("PATH", ""))
    if not mathlib.is_dir() and not (args.mathlib or args.packages):
        subprocess.run([lake, "--keep-toolchain", "env", lean, "--version"], cwd=HERE, env=env, check=True)
    if not (mathlib / "Mathlib").is_dir():
        raise FileNotFoundError(f"Missing pinned mathlib sources in {mathlib}")
    with ZipFile(archive_path(args.upstream_archive, build)) as archive:
        graph, external = sources(archive, mathlib, source_root)
    digest = sha256()
    for name in sorted(graph):
        path = source_root / module_path(name, ".lean")
        contents = path.read_text(encoding="utf-8").encode("utf-8")
        digest.update(name.encode("utf-8") + b"\0" + sha256(contents).digest())
    print(f"BMS compiler {REV}; archive SHA-256 {ARCHIVE_HASH}", flush=True)
    print(f"Proof source SHA-256 {digest.hexdigest()}", flush=True)
    lib = Path(".lake/build/lib/lean")
    missing = [m for m in external if m.startswith("Mathlib.")
               and not (mathlib / lib / module_path(m, ".olean")).is_file()]
    if missing:
        targets = [f"+{m}:olean" for m in missing]
        if args.mathlib or args.packages:
            raise FileNotFoundError("Build the missing mathlib modules: lake build " + " ".join(targets))
        subprocess.run([lake, "--keep-toolchain", "build", *targets], cwd=HERE, env=env, check=True)
    libraries = [mathlib / lib] + sorted(p for p in packages.glob("*/.lake/build/lib/lean") if p.is_dir())
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [object_root, *libraries])
    print(f"Building {len(graph)} proof modules, {args.jobs} single-threaded workers", flush=True)
    check_modules(graph, lean, env, args.jobs, source_root, object_root)
    subprocess.run([bindir / ("leanchecker" + binary), "-v", *REPLAY], cwd=source_root, env=env, check=True)
    print(f"Verified {TARGET} and replayed {len(REPLAY)} modules.", flush=True)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
