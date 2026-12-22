#!/usr/bin/env python3
"""Four ranks suffice for optimal additive distortion. Local, exact checks."""
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from checks.export_hulls import lines, write

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
DATA = ROOT / "checks" / "three.json"
PIN = "0df444a360eaa60ab8c11dca51a86af692955474"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def run(cmd, cwd=ROOT, env=None):
    out = subprocess.run(cmd, cwd=cwd, env=env, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if out.returncode:
        print(out.stdout, flush=True)
        out.check_returncode()
    return out.stdout


def source_files():
    files = {}
    for p in ROOT.rglob("*"):
        name = p.relative_to(ROOT)
        if set(name.parts) & {".git", ".lake", "__pycache__"} or name.as_posix() == "SHA256SUMS":
            continue
        if name.as_posix() == "lean/lake-manifest.json":
            continue  # Lake's generated resolution, checked separately
        require(not p.is_symlink(), f"symbolic link {name}")
        if p.is_file():
            files[name.as_posix()] = p.read_bytes()
    return files


def digest(files):
    return "".join(f"{sha256(data).hexdigest()}  {name}\n" for name, data in sorted(files.items()))


def inventory():
    files = source_files()
    require(digest(files) == (ROOT / "SHA256SUMS").read_text(), "release inventory mismatch")
    require(files["lean/lean-toolchain"].strip() == b"leanprover/lean4:v4.33.1", "toolchain")
    require(('rev = "' + PIN + '"').encode() in files["lean/lakefile.toml"], "mathlib revision")
    manifest = LEAN / "lake-manifest.json"
    if manifest.exists():
        libs = json.loads(manifest.read_text())["packages"]
        require([p["rev"] for p in libs if p["name"] == "mathlib"] == [PIN], "mathlib resolution")
    reports(deps(), statements())
    damaged_reports()
    print("Complete source inventory and saved report tests passed.")


def deps():
    return (ROOT / "records/dependencies.txt").read_text()


def statements():
    return (ROOT / "records/statements.txt").read_text()


def reports(dep, stmt):
    names = {
        "FourRanks.localize_full",
        "FourRanks.localize_four",
        "FourRanks.Core.Insert.three_pairs",
        "FourRanks.Core.Insert.prepare",
        "FourRanks.Core.Insert.Ready.insertion",
        "FourRanks.Core.Insert.insertion_lemma",
        "FourRanks.Core.Insert.answer",
        "FourRanks.Core.Insert.guarantee",
        "FourRanks.Core.Insert.same_counts",
        "FourRanks.Core.three_names",
        "FourRanks.Core.Insert.sharp_formats",
        "FourRanks.Core.Insert.Gap.value",
        "FourRanks.Core.Insert.Gap.separation",
        "FourRanks.Core.Insert.sharp_electorates",
        "FourRanks.Core.Insert.uniform_thresholds",
        "FourRanks.Core.Insert.Program.optimum",
        "FourRanks.Core.Insert.Program.rule",
        "FourRanks.Cells.payoff",
    }
    dep = re.sub(r"\n[ \t]+", " ", dep)
    rows = re.findall(r"^checked [1-9]\d* project declarations for (\S+), axioms "
                      r"\[propext, Classical.choice, Quot.sound\]$", dep, re.M)
    require(len(rows) == len(names) == len(dep.splitlines()) and set(rows) == names, "dependency rows")
    roots = re.findall(r"^(FourRanks\.\S+)\s", stmt, re.M)
    require(Counter(roots) == Counter(names), "root statements")
    signature = """FourRanks.Core.Insert.uniform_thresholds :
      ∃ w, FourRanks.Core.Sharp w ∧ (∀ (y : ℝ), 0 < y → FourRanks.Core.g y = 0 → y = w) ∧
      ∀ (exactSum : Bool), ¬FourRanks.Core.Insert.Electorates 5 (FourRanks.Core.Insert.Prefix 3) exactSum w ∧
      ∀ (b : ℝ), ((∀ (m : ℕ), 2 ≤ m → FourRanks.Core.Insert.Electorates m Function.Injective exactSum b) ↔ w ≤ b) ∧
      ∀ (s : ℕ), 4 ≤ s → ((∀ (m : ℕ), 2 ≤ m → FourRanks.Core.Insert.Electorates m
      (FourRanks.Core.Insert.Prefix s) exactSum b) ↔ w ≤ b)"""
    ty = stmt.split("FourRanks.Core.Insert.uniform_thresholds :", 1)
    require(len(ty) == 2, "missing threshold")
    first = ty[1].split("\nFourRanks.", 1)[0]
    require(first.split() == signature.split(" :", 1)[1].split(), "uniform threshold type")
    for key in ("admissible", "lottery", "entry", "regret", "Core.Sharp", "Core.g",
                "Core.Insert.Electorates", "Core.Insert.Bounds", "Core.Insert.Prefix",
                "Core.Insert.Program.score", "Core.Insert.Program.constraint",
                "Core.Insert.Program.objective", "Core.Insert.Program.Optimal", "Cells.verify"):
        require(re.search(r"^(def|structure) FourRanks\." + re.escape(key) + r"\b", stmt, re.M),
                "missing definition " + key)


def damaged_reports():
    d, t = deps(), statements()
    for label, changed_d, changed_t in [
        ("lost root", "\n".join(d.splitlines()[1:]), t),
        ("additional axiom", d.replace("Quot.sound", "Quot.sound, sorryAx"), t),
        ("missing independent lower bound", d, t.replace("Insert.Gap.value ", "Insert.Gap.lost ")),
        ("extra hypothesis", d, t.replace("uniform_thresholds :", "uniform_thresholds (h : False) :")),
        ("fifth position", d, t.replace("4 ≤ s →", "5 ≤ s →")),
        ("omitted small fields", d, t.replace("2 ≤ m →", "3 ≤ m →")),
        ("weaker separation", d, t.replace("Electorates 5", "Electorates 6")),
        ("missing program objective", d, t.replace("def FourRanks.Core.Insert.Program.objective",
                                                 "def FourRanks.Core.Insert.Program.lost")),
    ]:
        require((d, t) != (changed_d, changed_t), "inactive damage test " + label)
        try:
            reports(changed_d, changed_t)
        except RuntimeError as e:
            print("Rejected", label, "-", e)
        else:
            raise RuntimeError("accepted " + label)


def example():
    """The ADX ballot at Q. All three indices in the coefficient are Q."""
    data = json.loads(DATA.read_text())
    rows = list(lines(data))
    count, n, den = rows[0]
    q, p = rows[1][:n], rows[count + 1]
    require([Fraction(x, den) for x in q] == [Fraction(i, 7) for i in (2, 2, 2, 1, 0)],
            "Q mismatch")
    # The price is 12 divided by the rival's rank, unless the winner
    # is that rival or appears earlier. Unreported names have rank four.
    ranks = [1, 4, 4, 2, 3]
    prices = [[0 if i == j or ranks[j] < ranks[i] else 12 // ranks[i]
               for j in range(n)] for i in range(n)]
    mass = sum(q) * sum(p)
    loss = sum(q[i] * p[j] * prices[i][j] for i in range(n) for j in range(n))
    print("Hull 1, prefix [0,3,4], vertex triple (Q,Q,Q)")
    print(f"Rival counts {q}, winner counts {p}, ranks {ranks}")
    print("Prices in twelfths", prices)
    print(f"M = {mass}, L = {loss}, 7·3L = {21*loss}, 24·3M = {72*mass}")
    require(mass > 0 and 7 * loss == 24 * mass, "equality example failed")
    print(f"Payoff = L/(12M) = {Fraction(loss, 12 * mass)}. Bonus is zero.")


def archived(tmp):
    require(__debug__ and not os.getenv("PYTHONOPTIMIZE"), "enable Python assertions")
    for script in ("additive.py", "three.py", "three_finite.py"):
        print(f"Running {script}", flush=True)
        out = run([sys.executable, "-B", "checks/" + script])
        print(out, end="", flush=True)
        if script == "three.py":
            require("Total tested 331456" in out, "missing coefficient total")
    exe = tmp / "counts"
    run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
         "checks/additive_counts.cpp", "-o", str(exe)])
    table = subprocess.check_output([str(exe)])
    require(table == (ROOT / "results/additive.csv").read_bytes(), "voter table changed")
    print("98 integer profiles reproduced byte for byte.")


def audit(log):
    files = (LEAN / "modules.txt").read_text().splitlines()
    require(Counter(files) == Counter(p.name for p in LEAN.glob("*.lean")),
            "module inventory mismatch")
    require(re.findall(r"^Checking (\S+)$", log, re.M) == files, "build order mismatch")
    before, report = log.split("Checking CheckProofs.lean\n")
    dep, stmt = report.split("Checking PaperTypes.lean\n")
    reports(dep, stmt)
    require(dep.split() == deps().split(), "dependency report changed")
    require(stmt.split() == statements().split(), "statement or definition changed")
    print("Matched the 18 dependency roots, types and displayed definitions.")
    expected = []
    for file in files:
        src = (LEAN / file).read_text()
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|opaque)\b", src),
                f"review unsupported declaration in {file}")
        expected += re.findall(r"^#print axioms (\S+)$", src, re.M)
    actual = []
    for line in re.sub(r"\n[ \t]+", " ", before).splitlines():
        if not line.strip() or line.startswith("Checking "):
            continue
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line)
        if m:
            require(set(m[2].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
                    f"unexpected axioms {line}")
        else:
            m = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
            require(m, f"unexpected compiler output {line}")
        require(m[1].startswith("FourRanks."), "declaration namespace mismatch")
        actual.append(m[1].split(".")[-1])
    expected = [name.split('.')[-1] for name in expected]
    require(Counter(expected) == Counter(actual), "missing or duplicated axiom reports")
    print(f"Lean passed {len(files)} modules, {len(actual)} reports. Standard axioms only.")


def prepare_env(tmp):
    env = os.environ.copy()
    if not env.get("MATHLIB_PACKAGES"):
        run(["lake", "update"], LEAN)
        run(["lake", "exe", "cache", "get"], LEAN)
    deps = Path(env.get("MATHLIB_PACKAGES", LEAN / ".lake/packages")).resolve()
    env["MATHLIB_PACKAGES"] = str(deps)
    if (deps / "mathlib" / ".git").exists():
        head = run(["git", "rev-parse", "HEAD"], deps / "mathlib").strip()
        require(head == PIN, "wrong mathlib commit")
    else:
        print("Using an external binary mirror. Verify its correspondence to", PIN)
    version = run([env.get("LEAN_BIN", "lean"), "--version"], LEAN)
    require("version 4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, "wrong Lean version")
    print(version.strip())
    obj = tmp / "olean"
    obj.mkdir()
    env["LEAN_BUILD_DIR"] = str(obj)
    return env


def negative(env, tmp, good):
    data = good.read_text().splitlines()
    cases = [
        ("wrong shape", 0, "7 5 1904", "wrong shape"),
        ("lost mass", 1, "0 0 0 0 0 0", "wrong vertex length or mass"),
        ("negative", 9, "0 0 0 -1 0", "invalid natural number"),
        ("empty diagonal", 9, "0 0 0 0 0", "rejected hull 1"),
        ("broken symmetry", 10, "999999 0 0 0 0", "rejected hull 1"),
        ("bad payoff", 9, "0 0 0 0 1", "rejected hull 1"),
    ]
    for label, index, replacement, expected in cases:
        rows = data.copy()
        rows[index] = replacement
        path = tmp / "bad.txt"
        path.write_text("\n".join(rows) + "\n")
        run_bad = subprocess.run(["sh", "check.sh", str(path)], cwd=LEAN, env=env, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(run_bad.returncode and expected in run_bad.stdout and "PANIC" not in run_bad.stdout,
                f"unexpected outcome for {label}: {run_bad.stdout[:500]}")
        print(f"Rejected {label}: {run_bad.stdout.strip()}", flush=True)


def kernel(env):
    obj = Path(env["LEAN_BUILD_DIR"])
    compiler = env.get("LEAN_BIN", "lean")
    prefix = Path(run([compiler, "--print-prefix"], LEAN, env).strip())
    checker = prefix / "bin" / "leanchecker"
    libs = sorted(Path(env["MATHLIB_PACKAGES"]).glob("*/.lake/build/lib/lean"))
    env = dict(env, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str, [obj, *libs])))
    modules = (LEAN / "modules.txt").read_text().splitlines()
    for file in modules:
        name = Path(file).stem
        result = run([str(checker), "-v", name], obj, env)
        require(result.splitlines() == ["replaying " + name], "kernel did not replay " + name + ": " + result)
        print(result, end="", flush=True)
    print(f"Kernel replayed {len(modules)} modules.")


def lean(tmp):
    env = prepare_env(tmp)
    log = run(["sh", "check.sh"], LEAN, env)
    print(log, end="", flush=True)
    audit(log)
    kernel(env)
    cert = tmp / "vertices.txt"
    write(cert, json.loads(DATA.read_text()))
    print("Expanded vertex file SHA256", sha256(cert.read_bytes()).hexdigest())
    negative(env, tmp, cert)
    verdict = run(["sh", "check.sh", str(cert)], LEAN, env)
    require("PANIC" not in verdict and verdict.endswith("Cells.verify passed for 331456 tests.\n"),
            "unexpected checker output")
    print(verdict, end="")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode", choices=["example", "archive", "lean", "all", "hashes"])
    mode = ap.parse_args().mode
    if mode in ("all", "hashes"):
        inventory()
    if mode in ("all", "example"):
        example()
    with TemporaryDirectory(prefix="four-ranks-") as folder:
        if mode in ("all", "archive"):
            archived(Path(folder))
        if mode in ("all", "lean"):
            lean(Path(folder))


if __name__ == "__main__":
    main()
