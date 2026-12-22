# Replaying the argument

A candidate is a possible winner. A place is a reported position on a ballot. Their counts play different roles.

## Three candidates

[Ballots](lean/Ballots.lean) and [Game](lean/Game.lean) define the finite comparison. [Single](lean/Single.lean) passes between real profiles and the response to a rival lottery by minimax. [Whole](lean/Whole.lean) proves the equivalence with integer count vectors using approximation and the nonnegative bound. [Root](lean/Root.lean) proves existence, uniqueness and an enclosure for the positive quintic root. [Triangle](lean/Triangle.lean) and [Value](lean/Value.lean) solve the maximization. [Orders](lean/Orders.lean), [Strategies](lean/Strategies.lean) and [Saddle](lean/Saddle.lean) give the entries and the sharp witness. [OffTriangle](lean/OffTriangle.lean) handles the remaining ranges. [ThreeNames](lean/ThreeNames.lean) permutes the names and joins the results for the six possible orders. These proofs have no computational premise from the hull tests.

## The first response with any number of candidates

Start at [scale_exists](lean/FirstResponse.lean). For a rival lottery q it gives the positive scale t at which the positive parts of tq minus 3/25 form a lottery p. A name is active when its response p is positive. The premise in [localize_full](lean/FullBallot.lean) is that the original payoff on one full ranking reaches 18/65. [localize_four](lean/FourBallot.lean) tests 27821/100000 on a [Report](lean/ReportedRows.lean) with four distinct reported positions ahead of all names tied at the end. Use the full-ranking result when all names are ranked. Each conclusion gives exactly three active names. Divide q by the total q mass on those three. Each active weight lies strictly between 11/50 and 11/25, and every other weight is at most 3/34.

1. [KeepPayoff](lean/KeepPayoff.lean) compares the numerator with the threshold times the denominator. An inactive name can be retained at full slack if its row coefficient reaches the threshold and deleted otherwise. This preserves the threshold inequality. [KeptRanks](lean/KeptRanks.lean) compresses the strict order on retained names.
2. For a strict order [FullTail](lean/FullTail.lean) telescopes a quadratic bound for all lengths at least five. [FullThree](lean/FullThree.lean) excludes lengths one, two and four and bounds the three remaining coordinates. [ActiveMass](lean/ActiveMass.lean) converts these to the original normalized weights.
3. With two or more retained unreported names, [TailMass](lean/TailMass.lean) bounds their contribution using the sum of squares. [PrefixBound](lean/PrefixBound.lean) reduces the reported part to a quadratic in the omitted mass. At five unreported names the bound extends by induction. For two through five [OmittedCases](lean/OmittedCases.lean) checks exact squares, including 34741/124875 for two reported and two unreported. [FourBallot](lean/FourBallot.lean) applies the bounds to the actual rows. With at most one retained unreported name the retained order is strict.

These arguments require neither the decimal table nor the face search in additive.py. The proof does not certify every numerical entry in that table. The premise about a high first-response payoff is essential. [The second response and the full composition](PROOFS.md) now handle all ballots. The paper's list of insertion coefficients is unnecessary for this proof.

## Three reported places

Read [checks/three.json](checks/three.json) as nine separate lists of vertices. Each vertex has a rival vector. Each symmetric vertex pair has an unnormalized winner vector. [export_hulls.py](checks/export_hulls.py) expands the rational data into integer arrays. It supplies neither the ballots to test nor the answer. [Replay.lean](lean/Replay.lean) pads the prefixes with outsiders, builds ranks and checks the expected vertex and name counts. Positions start at 1. Every unreported name is assigned rank 4.

1. [Prices](lean/Prices.lean) assigns zero for the same name or an earlier winner. Otherwise the price in twelfths is 12 over the rival rank, including 3 for two distinct unreported names. The Boolean in [Payoff](lean/Payoff.lean) checks rank validity and every price before it uses [Execute](lean/Execute.lean).
2. For vertices $(a,b,c)$ take $M$ to be the total rival mass at $a$ times the total winner mass at $(b,c)$. Take $L$ to be their pairwise product weighted by that price and summed. In [Sorted](lean/Sorted.lean), triple adds the three choices for the single vertex with multiplicity. The integer test is $7\,\mathrm{triple}(L)+\mathrm{bonus}\le24\,\mathrm{triple}(M)$. The bonus is the maximum of the three pairwise products of vertex indicators. Only the first vertex in each of the first four lists has indicator zero.
3. The executable checks symmetry, strictly positive rival totals, strictly positive diagonal winner totals and all nondecreasing triples including repeats. The theorem check_iff proves that its Boolean means precisely these conditions. [Hull](lean/Hull.lean), [Cells](lean/Cells.lean) and [Mixture](lean/Mixture.lean) pass from sorted triples to arbitrary convex weights and the normalized payoff. The price factor 12 converts 24/7 to 2/7. The exact additional term appears in Cells.payoff.
4. A second path through [three.py](checks/three.py) uses the same input but its own prefix and coefficient tests. Expect 331,456 tests. The Lean evaluator runs as an external program. The kernel verifies the implication from the Boolean on one input. Running the evaluator supplies finite evidence for the data set, subject to its input parser and enumeration.

### Equality to check by hand

For prefix [0,3,4] in hull 1 and three repeats of its first vertex, use rivals (544,544,544,272,0), winners (316,316,316,78,0) and ranks (1,4,4,2,3). Then $M=1953504$ and $L=6697728$. The bonus vanishes and both $7(3L)$ and $24(3M)$ equal 140652288. The resulting payoff is exactly 2/7. Run the example to print all 25 integer prices. The negative tests corrupt shape, mass, a sign, diagonal positivity, symmetry and payoff. Each must be rejected for its intended reason.

## Reproduction

Use Python 3.12 with assertions enabled, a C++17 compiler, Git and elan. Lean 4.33.1 and the Mathlib revision are pinned under [lean](lean/lakefile.toml). From the repository root run

```sh
python3 -B verify.py hashes
python3 -B verify.py example
python3 -B verify.py all
```

Mode archive runs the original three Python programs and the C++ enumeration, comparing the 98 rows for sizes 3 through 100 byte for byte with [additive.csv](results/additive.csv). Mode lean builds all 53 modules in the order given in [modules.txt](lean/modules.txt), checks the printed axioms, transitive dependencies and theorem statements, runs leanchecker on each module in isolation from prior builds, then tests malformed hull input and replays the good file. Mode all runs both groups and checks the file inventory. The hashes mode checks the saved statement and dependency records, including eight damaged variants. It does not build Lean.

The driver runs Lake to fetch dependencies and their binary cache unless MATHLIB_PACKAGES points to an existing package directory. The Lean compiler must be the pinned version, with leanchecker under the same prefix. Use LEAN_BIN to select it explicitly. The recorded runs use Big Red 200 and prebuilt libraries at the pinned revision. When using a binary mirror without Git metadata, confirm its source revision separately. The driver checks the revision of a regular Mathlib checkout and, when present, its generated Lake manifest entry. Local Git metadata, Lake build and resolution files, and Python bytecode caches are excluded from the distribution inventory. The dependency imports remain trusted. A kernel replay rechecks the local modules against those imports.

## Remaining written steps

The three-place upper bound still requires the localization for that format, coverage by the nine hulls, and correspondence of the outsider slots and supplied vertices with every case in the proof. The five-name lower bound and all four-place and full-information threshold results in [the map](PROOFS.md) are independent of this calculation. Quantitative stability, identification from top-two frequencies, fixed-n classifications, the rounding rate and the optimality claims for specific rows of the finite table still rely on written arguments. The optional SciPy example is illustrative.

## Recorded run

[lean.log](records/lean.log) and [checks.log](records/checks.log) come from a complete run of `verify.py all` on 21 December 2026, from a freshly extracted copy, with Python 3.12.11 and Lean 4.33.1. The two files are excerpts. They leave out machine details and the output of the file inventory. That run used the same Lean sources, checks, example, results, driver, [statements](records/statements.txt) and [dependencies](records/dependencies.txt) as this repository. The guides were reorganized afterwards, so [SHA256SUMS](SHA256SUMS) is newer than the run.
