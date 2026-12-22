# Replaying the argument

A candidate is a possible winner. A place is a reported position on a ballot. Their counts play different roles.

## Three candidates

[Ballots](lean/Ballots.lean) and [Game](lean/Game.lean) define the finite comparison. [Single](lean/Single.lean) passes between real profiles and the response to a rival lottery by minimax. [Whole](lean/Whole.lean) proves the equivalence with integer count vectors using approximation and the nonnegative bound. [Root](lean/Root.lean) proves existence, uniqueness and an enclosure for the positive quintic root. [Triangle](lean/Triangle.lean) and [Value](lean/Value.lean) solve the maximization. [Orders](lean/Orders.lean), [Strategies](lean/Strategies.lean) and [Saddle](lean/Saddle.lean) give the entries and the sharp witness. [OffTriangle](lean/OffTriangle.lean) handles the remaining ranges. [ThreeNames](lean/ThreeNames.lean) permutes the names and joins the results for the six possible orders. These proofs have no computational premise from the hull tests.

## The first response with any number of candidates

Start at [scale_exists](lean/FirstResponse.lean). For a rival lottery q it gives the positive scale t at which the positive parts of tq minus 3/25 form a lottery p. A name is active when its response p is positive. The premise in [localize_full](lean/FullBallot.lean) is that the original payoff on one full ranking reaches 18/65. [localize_four](lean/FourBallot.lean) tests 27821/100000 on a [Report](lean/ReportedRows.lean) with four distinct reported positions ahead of all names tied at the end. Use the full-ranking result when all names are ranked. Each conclusion gives exactly three active names. Divide q by the total q mass on those three. Each active weight lies strictly between 11/50 and 11/25, and every other weight is at most 3/34.

1. [KeepPayoff](lean/KeepPayoff.lean) compares the numerator with the threshold times the denominator. An inactive name can be retained at full slack if its row coefficient reaches the threshold and deleted otherwise. This preserves the threshold inequality. [KeptRanks](lean/KeptRanks.lean) compresses the strict order on retained names.
2. For a strict order [FullTail](lean/FullTail.lean) telescopes a quadratic bound for all lengths at least five. [FullThree](lean/FullThree.lean) excludes lengths one, two and four and bounds the three remaining coordinates. [ActiveMass](lean/ActiveMass.lean) converts these to the original normalized weights.
3. With two or more retained unreported names, [TailMass](lean/TailMass.lean) bounds their contribution using the sum of squares. [PrefixBound](lean/PrefixBound.lean) reduces the reported part to a quadratic in the omitted mass. At five unreported names the bound extends by induction. For two through five [OmittedCases](lean/OmittedCases.lean) checks exact squares, including 34741/124875 for two reported and two unreported. [FourBallot](lean/FourBallot.lean) applies the bounds to the actual rows. With at most one retained unreported name the retained order is strict.

These arguments require neither the decimal table nor the face search in additive.py. The proof does not certify every numerical entry in that table. The premise about a high first-response payoff is essential. [The second response and the full composition](PROOFS.md) handle all ballots. The paper's list of insertion coefficients is unnecessary for this proof.

## Three reported places

The 2/7 bound is a Lean theorem, [thm_short](lean/Paper.lean) with its equality cases in [thm_three](lean/Paper.lean). Its finite part is checked twice, by Lean's kernel and by an independent Python program. [three.json](checks/three.json) is the common source of the winner vectors.

### The kernel check

1. [place_data.py](checks/place_data.py) writes the nine polytopes to [PlaceData1 to 9](lean/PlaceData1.lean) as whole numbers. It supplies neither the ballots to test nor the answer.
2. [cost](lean/PlaceCost.lean) is the price of a ballot in twelfths. A rival reported in place i costs 12/i against every name reported later or not at all. Two distinct unreported names cost 3. A retained name is reported at most once, and the symbols n and n+1 stand for an outside name of the largest allowed weight and of weight zero.
3. For vertices $(i,j,k)$ take $M$ to be the total rival mass at $i$ times the total winner mass at $(j,k)$, and $L$ the pairwise product weighted by the price. Both are summed over the three choices of the single vertex. [Certified](lean/PlaceCost.lean) asks for $7L+\mathrm{bonus}\le24M$ for every ballot and every triple $i\le j\le k$. The price factor 12 converts 24/7 to 2/7. The bonus is one unless two of the three vertices are the extremal rival lottery, which is the first vertex of the first four polytopes.
4. [certified](lean/PlaceCheck.lean) proves Certified from a run of a fast evaluator, which packs the losses at all vertices into one natural number. The kernel performs the run and a wrong evaluator could not be proved sound.

### The older evaluator

[Payoff](lean/Payoff.lean) and [Replay](lean/Replay.lean) come from the first version of this repository. Replay runs the same test as compiled code on a file written by [export_hulls.py](checks/export_hulls.py). No statement in Paper uses it, and [CheckPaper](lean/CheckPaper.lean) stops if one does. It remains as a second path, together with [three.py](checks/three.py), which has its own prefix and coefficient tests. Expect 331,456 tests from each. The negative tests corrupt shape, mass, a sign, diagonal positivity, symmetry and payoff. Each must be rejected for its intended reason.

### Equality to check by hand

For prefix [0,3,4] in hull 1 and three repeats of its first vertex, use rivals (544,544,544,272,0), winners (316,316,316,78,0) and ranks (1,4,4,2,3). Then $M=1953504$ and $L=6697728$. The bonus vanishes and both $7(3L)$ and $24(3M)$ equal 140652288. The resulting payoff is exactly 2/7. Run the example to print all 25 integer prices.

## Reproduction

Use Python 3.12 with assertions enabled, a C++17 compiler, Git and elan. Lean 4.33.1 and the Mathlib revision are pinned under [lean](lean/lakefile.toml). From the repository root run

```sh
python3 -B verify.py hashes
python3 -B verify.py example
python3 -B verify.py all
```

Mode archive runs the original three Python programs and the C++ enumeration, comparing the 98 rows for sizes 3 through 100 byte for byte with [additive.csv](results/additive.csv). It also regenerates the 15 Lean data files and compares them byte for byte. Mode lean builds all 126 modules in the order given in [modules.txt](lean/modules.txt), checks the printed axioms, transitive dependencies, computations used and theorem statements, runs leanchecker on each module in isolation from prior builds, then tests malformed hull input and replays the good file. Mode all runs both groups and checks the file inventory. The hashes mode checks the saved statement, dependency and computation records, including thirteen damaged variants. It does not build Lean.

The driver runs Lake to fetch dependencies and their binary cache unless MATHLIB_PACKAGES points to an existing package directory. The Lean compiler must be the pinned version, with leanchecker under the same prefix. Use LEAN_BIN to select it explicitly. The recorded runs use Big Red 200 and prebuilt libraries at the pinned revision. When using a binary mirror without Git metadata, confirm its source revision separately. The driver checks the revision of a regular Mathlib checkout and, when present, its generated Lake manifest entry. Local Git metadata, Lake build and resolution files, and Python bytecode caches are excluded from the distribution inventory. The dependency imports remain trusted. A kernel replay rechecks the local modules against those imports.

## What to trust

A reader who accepts Lean's kernel and Mathlib needs to check only that the statements say what the paper says. The statements are in [Paper](lean/Paper.lean), and the definitions they use are printed in [statements.txt](records/statements.txt). No source file contains sorry, a new axiom, native_decide or an unsafe declaration, and the audit script rejects them. Every statement depends only on propext, Classical.choice and Quot.sound. The Python and C++ programs, the data generators and the older evaluator are not trusted by any statement in Paper.

Running time, numerical solver tolerances, random sampling and the optional SciPy example are not formalized.

## Recorded run

[lean.log](records/lean.log) and [checks.log](records/checks.log) come from a complete run of `verify.py all` on 21 December 2026, on a fresh copy, with Python 3.12 and Lean 4.33.1. The two files are excerpts. They leave out machine details and the output of the file inventory. That run used the same Lean sources, checks, example, results, driver, [statements](records/statements.txt), [dependencies](records/dependencies.txt) and [computations](records/computations.txt) as this repository. It took 47 minutes with eight processor cores and about 10 GB of memory. The two logs and this paragraph were saved afterwards, so [SHA256SUMS](SHA256SUMS) is newer than the run.
