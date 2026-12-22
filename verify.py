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
from checks import place_data, table_data
from checks.export_hulls import lines, write

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
DATA = ROOT / "checks" / "three.json"
PIN = "0df444a360eaa60ab8c11dca51a86af692955474"

# Theorems proved by evaluating a finite test in Lean's kernel, by group. The
# proof of each statement in Paper.lean may use these and no other large test.
COMPUTATIONS = {
    "hulls": [f"Three.hull{k}_ok" for k in range(1, 10)],
    "fourVoters": ["FourVoters.sorted_check"],
    "rounding": ["close_check"],
    "gap": ["closer_check"],
    "box": ["Three.box_check"],
    "rows": [f"Table.good{k}" for k in range(1, 7)],
}
# Files with kernel evaluations. The second line has tables of a few cases only.
EVALUATED = {f"PlaceData{k}" for k in range(1, 10)} | {f"TableRows{k}" for k in range(1, 7)} | {
    "FourVoterCheck", "SmallCheck", "WholeCount",
    "Examples", "PlaceSpots", "SmallRounding", "Table", "ThreeEqual", "ThreeNear", "WholeNear", "WholeShape", "WholeThree"}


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
    reports(deps(), computations(), statements())
    damaged_reports()
    print("Complete source inventory and saved report tests passed.")


def deps():
    return (ROOT / "records/dependencies.txt").read_text()


def computations():
    return (ROOT / "records/computations.txt").read_text()


def statements():
    return (ROOT / "records/statements.txt").read_text()


def paper():
    """The statements of the paper, in order."""
    return re.findall(r"^#print axioms (\S+)$", (LEAN / "Paper.lean").read_text(), re.M)


def same_type(stmt, name, signature):
    ty = stmt.split(name + " :", 1)
    require(len(ty) == 2, "missing " + name)
    ty = ty[1].split("\nFourRanks.", 1)[0].replace("FourRanks.Paper.", "")
    require(ty.split() == signature.split(), "type of " + name)


def reports(dep, comp, stmt):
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
    rows = re.findall(r"^FourRanks\.Paper\.(\S+) uses [1-9]\d* project declarations, standard axioms, "
                      r"computations \[([^]]*)\]$", comp, re.M)
    require(len(rows) == len(comp.splitlines()) and [name for name, _ in rows] == paper(), "computation rows")
    require({x for _, used in rows for x in used.split(", ") if x} == set(COMPUTATIONS), "computation groups")
    # A line that starts with a name is a statement, unless it is the body of a definition.
    roots = re.findall(r"(?<!:=\n)^(FourRanks\.\S+)\s", stmt, re.M)
    names |= {"FourRanks.Paper." + x for x in paper()}
    names |= {"FourRanks." + x for group in COMPUTATIONS.values() for x in group}
    require(Counter(roots) == Counter(names), "root statements")
    same_type(stmt, "FourRanks.Core.Insert.uniform_thresholds", """
      ∃ w, FourRanks.Core.Sharp w ∧ (∀ (y : ℝ), 0 < y → FourRanks.Core.g y = 0 → y = w) ∧
      ∀ (exactSum : Bool), ¬FourRanks.Core.Insert.Electorates 5 (FourRanks.Core.Insert.Prefix 3) exactSum w ∧
      ∀ (b : ℝ), ((∀ (m : ℕ), 2 ≤ m → FourRanks.Core.Insert.Electorates m Function.Injective exactSum b) ↔ w ≤ b) ∧
      ∀ (s : ℕ), 4 ≤ s → ((∀ (m : ℕ), 2 ≤ m → FourRanks.Core.Insert.Electorates m
      (FourRanks.Core.Insert.Prefix s) exactSum b) ↔ w ≤ b)""")
    same_type(stmt, "FourRanks.Paper.thm_sharp", """
      (0 < γ ∧ 5 * γ ^ 5 + 42 * γ ^ 4 + 5348 * γ ^ 3 + 93960 * γ ^ 2 - 1728 * γ - 6912 = 0 ∧
      (∀ (y : ℝ), 0 < y → 5 * y ^ 5 + 42 * y ^ 4 + 5348 * y ^ 3 + 93960 * y ^ 2 - 1728 * y - 6912 = 0 → y = γ) ∧
      0.27830159364469009 ≤ γ ∧ γ ≤ 0.27830159364469010) ∧
      (sSup {x | ∃ n m, 0 < n ∧ 2 ≤ m ∧ R n m = x} = γ ∧ C 4 = γ ∧ C 3 = 2 / 7 ∧ γ < 2 / 7) ∧
      (∀ (n m : ℕ), 0 < n → 3 ≤ m → R n m = R n 3 ∧ 0 ≤ γ - R n 3 ∧ γ - R n 3 ≤ 1 / ↑n ^ 2) ∧
      ∀ (n m : ℕ), 35 ≤ n → 3 ≤ m → Rs 4 n m = R n m ∧ R n m = R n 3""")
    same_type(stmt, "FourRanks.Paper.thm_short", """
      C 1 = 1 / 2 ∧ C 2 = 1 / 3 ∧ C 3 = 2 / 7 ∧ (∀ (s : ℕ), 4 ≤ s → C s = γ) ∧ Rs 3 3 5 = 2 / 7""")
    for key in ("admissible", "lottery", "entry", "regret", "Core.Sharp", "Core.g",
                "Core.Insert.Electorates", "Core.Insert.Bounds", "Core.Insert.Prefix",
                "Core.Insert.Program.score", "Core.Insert.Program.constraint",
                "Core.Insert.Program.objective", "Core.Insert.Program.Optimal", "Cells.verify",
                "loss", "worst", "exactLoss", "Paper.γ", "Paper.R", "Paper.Rs", "Paper.C", "Paper.Close",
                "Three.Kind", "Three.ShapeOne", "Three.ShapeTwo", "Three.Certified", "Three.Settled",
                "FourVoters.Fits", "Close", "Closer", "Table.Row.Good"):
        require(re.search(r"^(@\[reducible\] )?(def|structure) FourRanks\." + re.escape(key) + r"\b", stmt, re.M),
                "missing definition " + key)


def damaged_reports():
    d, c, t = deps(), computations(), statements()
    for label, changed in [
        ("lost root", ("\n".join(d.splitlines()[1:]), c, t)),
        ("additional axiom", (d.replace("Quot.sound", "Quot.sound, sorryAx"), c, t)),
        ("missing independent lower bound", (d, c, t.replace("Insert.Gap.value ", "Insert.Gap.lost "))),
        ("extra hypothesis", (d, c, t.replace("uniform_thresholds :", "uniform_thresholds (h : False) :"))),
        ("fifth position", (d, c, t.replace("4 ≤ s →", "5 ≤ s →"))),
        ("omitted small fields", (d, c, t.replace("2 ≤ m →", "3 ≤ m →"))),
        ("weaker separation", (d, c, t.replace("Electorates 5", "Electorates 6"))),
        ("missing program objective", (d, c, t.replace("def FourRanks.Core.Insert.Program.objective",
                                                       "def FourRanks.Core.Insert.Program.lost"))),
        ("lost paper statement", (d, "\n".join(c.splitlines()[1:]), t)),
        ("unknown computation", (d, c.replace("[hulls]", "[hulls, other]"), t)),
        ("weaker three-place bound", (d, c, t.replace("FourRanks.Paper.C 3 = 2 / 7", "FourRanks.Paper.C 3 ≤ 2 / 7"))),
        ("later start for four ranks", (d, c, t.replace("35 ≤ n", "36 ≤ n"))),
        ("missing test", (d, c, t.replace("FourRanks.Three.Certified (H", "FourRanks.Three.Lost (H"))),
    ]:
        require((d, c, t) != changed, "inactive damage test " + label)
        try:
            reports(*changed)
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
    data = [*place_data.files(), *table_data.files()]
    for path, text in data:
        require(path.read_text() == text, "Lean data changed: " + path.name)
    print(f"{len(data)} Lean data files reproduced byte for byte.")


def audit(log):
    files = (LEAN / "modules.txt").read_text().splitlines()
    require(Counter(files) == Counter(p.name for p in LEAN.glob("*.lean")),
            "module inventory mismatch")
    require(re.findall(r"^Checking (\S+)$", log, re.M) == files, "build order mismatch")
    before, report = log.split("Checking CheckProofs.lean\n")
    dep, report = report.split("Checking CheckPaper.lean\n")
    comp, stmt = report.split("Checking PaperTypes.lean\n")
    reports(dep, comp, stmt)
    require(dep.split() == deps().split(), "dependency report changed")
    require(comp.split() == computations().split(), "computation report changed")
    require(stmt.split() == statements().split(), "statement or definition changed")
    print(f"Matched 18 dependency roots, {len(paper())} statements of the paper, types and displayed definitions.")
    expected = []
    for file in files:
        src = (LEAN / file).read_text()
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|opaque)\b", src),
                f"review unsupported declaration in {file}")
        require("decide +kernel" not in src or Path(file).stem in EVALUATED, f"review kernel evaluation in {file}")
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
