"""Fail-closed, single-pass project verification on the Linux build host."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from restate import ARGUMENTS, restate

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
TARGETS = ["BH.Response." + name for name in ARGUMENTS]
SLOT = " := by sorry"
BANNED = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|opaque|native_decide|unsafe|partial|run_tac|run_cmd)\b")
IMPORT = re.compile(r"^(?:public )?import (?:all )?([\w.]+)$", re.M)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def files():
    for parent, dirs, names in os.walk("."):
        dirs[:] = sorted(d for d in dirs if d not in {".git", ".lake"})
        for item in dirs + names:
            require(not (Path(parent) / item).is_symlink(), "symlink: " + item)
        for item in sorted(names):
            yield Path(parent) / item


def fingerprint():
    inputs = [p for p in files() if p.parts[0] != "docs" and p.name != "README.md"]
    return "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p}\n" for p in sorted(inputs))


def static_checks():
    paths = list(files())
    size = sum(p.stat().st_size for p in paths)
    require(size <= 524288000, "checkout exceeds 500 MiB")
    lean = sorted(p for p in paths if p.suffix == ".lean")
    graph = {}
    largest = 0
    for p in lean:
        code = p.read_text()
        lines = len(code.splitlines())
        largest = max(largest, lines)
        require(code.startswith("module\n") and lines <= 10000, f"module or line limit: {p}")
        imports = IMPORT.findall(code)
        require("Challenge" not in imports, "statement imported")
        if p.name == "Challenge.lean":
            require(imports == ["Mathlib"] and lines <= 300 and p.stat().st_size <= 32768,
                    "challenge imports or size")
            slots = ["BH.Response." + n for n in re.findall(r"^theorem (\w+)", code, re.M)
                     if n != "H_hermitian"]
            require(slots == TARGETS and code.count(SLOT) == len(TARGETS), "statement slots")
            code = code.replace(SLOT, "")
        if p.parts[0] == "BH" or p.name == "Solution.lean":
            graph[".".join(p.with_suffix("").parts)] = imports
        require(BANNED.search(code) is None, f"unexpected token in {p}")
    require(sorted(graph) == Path("checks/modules.txt").read_text().splitlines(), "module inventory")
    reachable = set()
    pending = ["Solution"]
    while pending:
        name = pending.pop()
        if name not in reachable and name != "Mathlib":
            reachable.add(name)
            pending.extend(graph[name])
    require(reachable == set(graph), "unconnected local proof module")
    cfg = json.loads(Path("comparator.json").read_text())
    require(cfg == {"challenge_module": "Challenge", "solution_module": "Solution",
                    "theorem_names": TARGETS, "permitted_axioms": AXIOMS}, "configuration")
    metadata = json.loads(Path("formalization.yaml").read_text())
    status = metadata["status"]
    require(status["axioms"] == AXIOMS and status["sorry_count"] == status["sorry_in_definitions"] == 0,
            "metadata scope")
    require(metadata["alignment"]["targets"] == TARGETS ==
            [row["declaration"] for row in status["main_results"]], "metadata targets")
    require(all(row["file"] == "Solution.lean" and row["comparator_config"] == "comparator.json"
                and row["axioms"] == AXIOMS and row["sorry_count"] == 0
                for row in status["main_results"]), "metadata results")
    require(sha256(Path("LICENSE").read_bytes()).hexdigest() ==
            "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30", "license bytes")
    require(Path("lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0", "Lean version")
    pkgs = json.loads(Path("lake-manifest.json").read_text())["packages"]
    require(len(pkgs) == 9 and all(p["type"] == "git" and re.fullmatch("[a-f0-9]{40}", p["rev"])
                                   for p in pkgs), "manifest")
    require(any(p["name"] == "mathlib" and p["inputRev"] == "v4.36.0" and
                p["rev"] == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842" for p in pkgs), "Mathlib")
    for name, namespace in (("axioms", "BH"), ("restated", "Independent")):
        expected = "".join(f"'{namespace}.Response.{n}' depends on axioms: [{', '.join(AXIOMS)}]\n"
                           for n in ARGUMENTS)
        require(Path("checks", name + ".txt").read_text() == expected, f"{name} axiom coverage")
    print(f"{len(lean)} Lean modules, maximum {largest} physical lines.")
    print(f"{len(graph)} modules in the solution closure, {len(TARGETS)} public targets.")
    print(f"Checkout: {size} bytes excluding .git and .lake (including current documentation).")
    print("Model and solution proof holes: 0. Independent statement slots:", len(TARGETS))


def capture(*cmd):
    return subprocess.check_output(cmd, text=True).strip()


def run(cmd, output, env=None):
    with output.open("wb") as log:
        result = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT, env=env)
    if result.returncode:
        raise RuntimeError(f"{cmd[0]} exited with status {result.returncode}, see {output}")


def check_build(path):
    expected = [i for i, line in enumerate(Path("Challenge.lean").read_text().splitlines(), 1)
                if line.startswith("theorem ") and not line.startswith("theorem H_hermitian ")]
    observed = []
    for line in path.read_text().splitlines():
        if "warning:" in line.lower():
            match = re.fullmatch(r"warning: Challenge\.lean:(\d+):8: declaration uses `sorry`", line)
            require(match, "unexpected build warning: " + line)
            observed.append(int(match[1]))
        require("error:" not in line.lower(), "build error: " + line[:200])
    require(sorted(observed) == expected, "expected one warning per independent statement slot")


def verify():
    jobs = int(os.environ["JOBS"])
    require(1 <= jobs <= 4 and os.environ["PYTHONHASHSEED"] == "0" and
            all(os.environ[name] == "1" for name in ("LEAN_NUM_THREADS", "LEAN_IMPORT_WORKERS",
                "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS")), "use scripts/verify.sh")
    static_checks()
    original = fingerprint()
    require(original == Path("docs/verification/sources.sha256").read_text(), "source hash mismatch")
    print("Source manifest SHA-256", sha256(original.encode()).hexdigest())
    print(capture("lean", "--version"))
    print(capture("lake", "--version"))
    work = Path(tempfile.mkdtemp(prefix="verify-", dir=".lake")).resolve().relative_to(ROOT)
    print("Run directory", work, flush=True)
    lake = ["lake", "--no-cache", "--no-ansi"]
    run([*lake, "--no-build", "build", "Mathlib"], work / "dependency.log")
    old = Path(".lake/build")
    if old.exists():
        require(old.is_dir() and not old.is_symlink(), "unexpected build path")
        old.rename(work / "preexisting")
        print("Preserved the previous project build. Rebuilding local modules.", flush=True)
    run([*lake, "build", "Challenge", "Solution"], work / "build.log")
    check_build(work / "build.log")
    env = os.environ.copy()
    env["LEAN_PATH"] = capture("lake", "env", "printenv", "LEAN_PATH")
    paths = [Path(p).resolve() for p in env["LEAN_PATH"].split(os.pathsep)]
    for name in [*Path("checks/modules.txt").read_text().splitlines(), "Challenge"]:
        obj = Path(*name.split(".")).with_suffix(".olean")
        require([root for root in paths if (root / obj).exists()] == [Path(".lake/build/lib/lean").resolve()],
                f"missing or shadowed {name}")
    shadow = work / "Restated.lean"
    shadow.write_text(restate())
    lean = ["lean", "-j1", "-DautoImplicit=false", "-Dpp.unicode.fun=true"]
    lib = Path(capture("lean", "--print-prefix")) / "lib/lean/libLake_shared.so"
    tasks = [
        ("axioms", [*lean, "Axioms.lean"]),
        ("restated", [*lean, str(shadow)]),
        ("interface", ["lean", "-j1", f"--load-dynlib={lib}", "--run", "scripts/Interface.lean",
                       "comparator.json", "checks/modules.txt"]),
        ("two_body", [sys.executable, "-B", "scripts/two_body.py"]),
    ]
    print(f"Build passed. Launching {len(tasks)} checks once with JOBS={jobs}.", flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = [(name, pool.submit(run, cmd, work / (name + ".txt"), env)) for name, cmd in tasks]
        for name, future in pending:
            future.result()
            fn = name + ".txt"
            subprocess.run(["cmp", str(Path("checks") / fn), str(work / fn)], check=True)
            print("cmp OK", fn, flush=True)
    require(fingerprint() == original, "verification input changed during the run")
    print("Single verification pass complete.")


if __name__ == "__main__":
    os.chdir(ROOT)
    if sys.argv[1:] == ["--manifest"]:
        sys.stdout.write(fingerprint())
    elif sys.argv[1:] == ["--static"]:
        static_checks()
    else:
        require(len(sys.argv) == 1, "usage: scripts/check.py [--manifest|--static]")
        verify()
