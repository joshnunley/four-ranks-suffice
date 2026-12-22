# Proof guide

[Paper.lean](lean/Paper.lean) states every claim of the paper. The first part of this guide covers the universal threshold and the four-rank rule. The [second part](#the-remaining-statements) covers everything else, and [the last part](#the-six-computations) covers the computations.

## The universal threshold

Open [Thresholds.lean](lean/Thresholds.lean) and the [printed statements](records/statements.txt). Under the namespace FourRanks.Core.Insert, **uniform_thresholds** packages the following claims about the paper's theorem on sharp additive distortion.

* The number γ is positive, satisfies $5x^5+42x^4+5348x^3+93960x^2-1728x-6912=0$, and is the only positive root. Its enclosure has endpoints $27830159364469009/10^{17}$ and $27830159364469010/10^{17}$.
* For every real b, a bound of b for all positive numbers of voters and at least two candidates is possible exactly when $b\ge\gamma$. This holds for full rankings and separately for each prefix length of at least four.
* Three places fail this test at γ on five candidates. [Gap.value](lean/ThreeGap.lean) gives the exact profile value $2/7$ for the three equally weighted ballots ADE, BDE, CDE. The rival and winner lotteries both use $(2,2,2,1,0)/7$. The two omitted names contribute $1/4$ against one another. Every row except E pays $2/7$ against this lottery. E pays $4/21$. Every column except E charges $2/7$ and E charges $5/14$. The formal proof computes those five rows and columns from the ballot definition.
* [sharp_electorates](lean/Voters.lean) also gives the sharp threshold separately for every fixed number of candidates at least three, taking the supremum over electorate sizes. Equality of worst cases separately at each voter count is a stronger statement, proved in [any_field](lean/SmallElectorates.lean).

[Electorates](lean/Voters.lean) quantifies a positive n, a rank function on n labeled voters, a lottery chosen *after* the reports, and all possible rivals and compatible utilities. Each voter has weight $1/n$. [Bounds](lean/FrontThree.lean) requires nonnegative utilities of total at most one, respecting all strict comparisons. With the Boolean exactSum true the total must equal one. The upper bound holds for both choices. The attaining row utility [level](lean/Ballots.lean) already sums to one.

[Prefix](lean/LongBallots.lean) requires exactly $\min(s,m)$ distinctly ordered names, followed by a single tied class. The rank labels encode comparisons, so gaps and the numerical label of the first name are immaterial. The model uses weak inequalities in utilities. For an actual prefix, compatible omitted names may be sorted in decreasing utility within the tied class. The Lean statement uses the comparison condition directly. It does not require strict utility gaps.

## From localization to insertion

The [first response](VERIFY.md#the-first-response-with-any-number-of-candidates) gives a scale and a lottery. If any legal ballot exceeds γ, the appropriate localization threshold is met. Exactly three names survive. Write $S$ for these names and $M=\sum_{i\in S} q_i$. In this section put $Q_i=q_i/M$ for **every** name. The active Q weights sum to one, their range lies inside $[.22,.44]$ and every outsider has $Q_i\le 3/34$.

The proof uses a shorter calculation than the word table in the appendix. The table remains a separate computation. [prepare](lean/InsertTriple.lean) sorts the active weights into $(a,b,c)$ and puts the three-name lottery $x/Z$ on them. Every winning probability is at most $3/5$. This is a single lottery chosen before any ballot. [InsertRanks](lean/InsertRanks.lean) uses one plus the number of strict predecessors as the position and permits a tie only at position five or later.

Fix the active names $i,j,k$ in ballot order, breaking ties arbitrarily. Write $u=p_j+p_k$, $A=Q_i u$, $v=Q_jp_k$ and $w=Q_kp_j$. The three-name comparison gives both $A+v/2\le\gamma$ and $A+w/2\le\gamma$. Each cross product is at most $.44\cdot .6=.264$.

For a target h, sum the three active row contributions and add, for each outsider x, $Q_x$ times its row payoff minus $Q_xh$. It suffices to bound this sum by h. Indeed the subtracted terms restore the factor $\sum_x Q_x=1/M$ on the right and multiplication by M recovers the original rival lottery. [Ready.total](lean/Insertion.lean) and [restore](lean/FourGuarantee.lean) implement this step. No estimate on the number of outsiders or their total mass is needed.

1. If the first two names are active, their payoff is at most $A+v/2$. Each outsider row pays at most $p_k/3\le .2$, even if omitted. The third active name has no payoff.
2. If the first position is outside, [Ready.charge](lean/InsertOut.lean) counts each positive excess among positions one through four at most once. Later positions pay at most $1/5$. At $h=.244$ the total excess is at most $.098$, or $.076$ when position two is active. For distinct active positions starting at two, the active part is at most $A/2+v/3\le .14+.264/12=.162$. Starting later, it is at most $A/2+v/4\le .14$. Both sums suffice. For tied final names use $h=.274$ and an excess of at most $.09$. If the first active position is unique, the active part is at most $A/2+(v+w)/5\le .14+3(v+w)/40\le .1796$. When all active positions are at least five, it is at most $(1-.22)/5=.156$.
3. If only the first of the first two names is active, put $E(u,h)=\tfrac3{34}((u/2-h)_++(u/3-h)_+)$. Only positions two and three can have positive excess. For a strict last pair we need $A+v/3+E(u,.267)\le .267$. For a tied last pair we need $A+(v+w)/5+E(u,.274)\le .274$.

[InsertPrices](lean/InsertPrices.lean) uses the ratio comparisons to take the larger of $v,w$ in the strict inequality. For each of three choices of first active name and the two possible last-pair cases, it suffices to bound the left side with zero, one or both positive excess terms. This gives eighteen polynomial signs after clearing Z. [InsertSigns](lean/InsertSigns.lean) uses the triangle with vertices $(1/3,1/3,1/3)$, $(.56,.22,.22)$ and $(.39,.39,.22)$. Its barycentric coordinates are $s=1-t-r$, $t=50(a-b)/17$ and $r=100(b-c)/17$. All three are nonnegative. The single-excess strict test starting with a uses degree five, and the single-excess tied test starting with c uses degree four. Each other test uses degree three. Lean expands and checks every sign by polynomial identities and nonnegativity. No precomputed coefficient list enters this proof.

[Ready.insertion](lean/Insertion.lean) joins the cases with the [active row bounds](lean/InsertInside.lean). [insertion_lemma](lean/EarlyGaps.lean) states the improved bounds for actual outsiders at the first two positions. [answer](lean/FourGuarantee.lean) composes both responses and [guarantee](lean/FourGuarantee.lean) applies minimax. [erase](lean/LongBallots.lean) handles prefixes longer than four by discarding information. In particular the proof also handles fields smaller than four.

## Matching lower bound

[ThreeNames](lean/ThreeNames.lean) supplies the sharp three-name threshold over integer electorates. [ExtendedOrders](lean/ExtendedOrders.lean) extends each of the six orders by a fixed ordering of all other names, truncating at the specified length. Every outside winner column charges a named rival the full reciprocal of its position. Moving all outside probability onto a fixed named candidate can only reduce the three relevant row payoffs. [same_counts](lean/FrontThree.lean) transfers any claimed upper bound on this larger field back to the three-name game with identical counts. The proof also handles negative b by testing $\max(b,0)$.

[SharpFormats](lean/SharpFormats.lean) completes the argument for finite menus and count vectors. [voters](lean/Voters.lean) reindexes a profile using copies of each ballot and proves equivalence to the individually labeled electorate. The implication from a putative voter guarantee needs only copied utilities. The reverse implication uses a menu indexed by the voters with one copy of each, so no utility vector is shared by assumption.

## Algorithm 1

[SparseRows](lean/SparseRows.lean) proves that the listed-name formula and the omitted-name formula are exactly the expected row payoffs. It subtracts the common weighted average of the omitted mass divided by five. Each row then has the correction $-p_a/5$ and a sum over ballots displaying that name. [ProgramRule](lean/ProgramRule.lean) proves feasibility equivalence, existence of a minimizer and, for every minimizer, an upper bound of γ and an attaining compatible unit-sum profile. The program works with arbitrary nonnegative voter weights summing to one. The proof concerns real optimization. Runtime, bit complexity, numerical solver tolerances and random sampling are outside it.

## The remaining statements

To compare Lean with the paper, read [Paper](lean/Paper.lean) and four definitions. [loss](lean/Loss.lean) is the least guarantee that a lottery can give for a profile with voter weights v. [worst](lean/Loss.lean) is the largest loss with n equally weighted voters. [entry](lean/Ballots.lean) is the regret on one ballot, and [Prefix](lean/LongBallots.lean) describes ballots that report s places. The theorems eq_regret and eq_regret_prefix show that entry agrees with the formulas in the paper.

| Statement in Paper | Proved in | Computations |
|---|---|---|
| thm_sharp | [Thresholds](lean/Thresholds.lean), [SharpThree](lean/SharpThree.lean), [SmallElectorates](lean/SmallElectorates.lean), [SmallRounding](lean/SmallRounding.lean), [FourRanksFinite](lean/FourRanksFinite.lean) | hulls, fourVoters, rounding, gap |
| thm_sharp_unit, prop_game, lem_single | [Loss](lean/Loss.lean), [Game](lean/Game.lean), [Voters](lean/Voters.lean) | none |
| strict_gaps, more_places | [Model](lean/Model.lean) | none |
| algorithm_one | [ProgramRule](lean/ProgramRule.lean) | none |
| hundred, ten, three_can_cost_more | [Examples](lean/Examples.lean), [SharpThree](lean/SharpThree.lean) | none |
| lem_core, lem_root, displayed_decimals | [Saddle](lean/Saddle.lean), [Value](lean/Value.lean), [Remarks](lean/Remarks.lean) | none |
| not_attained | [Irrational](lean/Irrational.lean) | none |
| prop_round | [Rounding](lean/Rounding.lean), [SmallRounding](lean/SmallRounding.lean) | rounding |
| eq_first, lem_loc | [FirstResponse](lean/FirstResponse.lean), [FullBallot](lean/FullBallot.lean), [FourBallot](lean/FourBallot.lean) | none |
| lem_outside | [EarlyGaps](lean/EarlyGaps.lean) | none |
| thm_structure, eq_freq | [Structure](lean/Structure.lean), [EarlyOutsiders](lean/EarlyOutsiders.lean) | none |
| all_rankings | [Remarks](lean/Remarks.lean) | none |
| thm_stab, thm_stab_converse, attaining_profiles | [NearMaximum](lean/NearMaximum.lean), [Stability](lean/Stability.lean) | none |
| large_electorates | [Stability](lean/Stability.lean) | fourVoters, rounding |
| cor_finite, finite_formula, integer_profiles | [Maximizers](lean/Maximizers.lean), [Counts](lean/Counts.lean), [ThreeFormula](lean/ThreeFormula.lean) | none |
| table_values | [Table](lean/Table.lean) | fourVoters, rows |
| small_electorates, four_voter_gap | [SmallElectorates](lean/SmallElectorates.lean), [FourVoters](lean/FourVoters.lean), [Examples](lean/Examples.lean) | fourVoters |
| lem_finitegap, worst_truncations | [SmallRounding](lean/SmallRounding.lean), [FourRanksFinite](lean/FourRanksFinite.lean) | gap |
| thm_short, lem_three_names, lem_three | [ShortLower](lean/ShortLower.lean), [ShortUpper](lean/ShortUpper.lean), [SharpThree](lean/SharpThree.lean) | hulls |
| first_choices | [Remarks](lean/Remarks.lean) | none |
| thm_three, thm_three_near | [ThreeEqual](lean/ThreeEqual.lean), [ThreeNear](lean/ThreeNear.lean) | hulls |
| root_scale | [WholeSharp](lean/WholeSharp.lean) | none |
| thm_threefinite_zero | [WholeSharp](lean/WholeSharp.lean) | hulls |
| thm_threefinite | [WholeSharp](lean/WholeSharp.lean), [WholeThree](lean/WholeThree.lean) | hulls, box |

### Structure and finite electorates

[Few](lean/EarlyOutsiders.lean) bounds the weight of the ballots that put an outsider first or second. [ThreeActive](lean/ThreeActive.lean) deduces that the optimal lottery of a profile with a large loss uses exactly three names, and [ThreeSolve](lean/ThreeSolve.lean) solves the game on them. [structure_theorem](lean/Structure.lean) joins the two. [CapThree](lean/CapThree.lean) and [Restrict](lean/Restrict.lean) move a worst profile to three names without changing the number of voters. [worst_profiles](lean/Maximizers.lean) and [four_places](lean/FourRanksFinite.lean) use this for full rankings and for four places. [Rounding](lean/Rounding.lean) proves the 1/n² rate from 256 voters on by a second-order estimate at the best distribution.

### Three reported places

[PlaceTrim](lean/PlaceTrim.lean) defines the first response with threshold 1/12 and proves that it already loses at most 571/2000 when it has at most three or at least nine active names, using the elementary bounds in [PlaceFar](lean/PlaceFar.lean). [PlaceCover](lean/PlaceCover.lean) and [PlaceSort](lean/PlaceSort.lean) show that the rival lotteries with four to eight active names lie in nine polytopes. For these, the bound at the vertices comes from the computation. [PlaceMixture](lean/PlaceMixture.lean) passes from vertices to all points, [PlaceEnds](lean/PlaceEnds.lean) handles outside names of any allowed weight, and [PlaceBallot](lean/PlaceBallot.lean) translates the result to actual ballots. [one_ballot](lean/SharpThree.lean) joins the cases and keeps a quadratic gap away from the lottery (2,2,2,1)/7. The gap gives the equality cases in [ThreeEqual](lean/ThreeEqual.lean) and the square-root estimate in [ThreeNear](lean/ThreeNear.lean).

For whole voters, [PlaceSpots](lean/PlaceSpots.lean) finds the twelve kinds of ballot that cost nothing at first order, [SecondOrder](lean/SecondOrder.lean) computes the second-order cost, and [WholeCount](lean/WholeCount.lean) minimizes it over whole counts. [WholeUpper](lean/WholeUpper.lean) to [WholeShape](lean/WholeShape.lean) show that the remaining terms cannot change the minimizer for large electorates and evaluate it exactly.

## The six computations

Each computation is a theorem proved by `decide +kernel`: Lean's kernel evaluates the test and accepts only the answer true. To review one, read its test, then the theorem that uses it. The numbers in the data files need no review, because wrong numbers would fail the test.

1. **hulls.** A [Hull](lean/PlaceCost.lean) lists the vertices of a polytope of rival lotteries and an answer for every pair of vertices, all as whole numbers. [Certified](lean/PlaceCost.lean) says that the average cost over every triple of vertices is at most 2/7 on every ballot, in whole numbers. The files [PlaceData1 to 9](lean/PlaceData1.lean) contain the nine polytopes. [PlaceCheck](lean/PlaceCheck.lean) contains a fast evaluator and [certified](lean/PlaceCheck.lean), the proof that a successful run establishes Certified. A reader who accepts the statement of Certified can skip the evaluator. [PlaceMixture](lean/PlaceMixture.lean) shows that the test on triples covers every mixture of the vertices.
2. **fourVoters.** By relabeling, the first of four ballots is 0123. For each of the 2,600 choices of the other three ballots, some lottery in a list of 79 keeps every row at 3/11 or less. [four_names](lean/FourVoters.lean) uses this when four names fill the first two places, and [few_names](lean/FourVoters.lean) treats the other profiles without computation.
3. **rounding.** For every size from 27 to 255, some count vector in a short list has a value within 1/n² of γ. The value is the closed formula of [ThreeFormula](lean/ThreeFormula.lean), and the test clears denominators. Smaller and larger sizes have ordinary proofs.
4. **gap.** The same for the sharper estimate of lem_finitegap at the sizes from 35 to 255.
5. **box.** After completing squares, the best whole counts of the twelve kinds of ballot lie in a small box. [in_box](lean/WholeCount.lean) proves this and [box_check](lean/WholeCount.lean) compares all points of the box.
6. **rows.** For each size n and claimed worst loss N/D, a branch and bound search over the numbers of first places shows that no count vector does better. The search is defined in [TableSearch](lean/TableSearch.lean), and [worst_upper](lean/TableSearch.lean) proves that a successful search implies the bound.

[place_data.py](checks/place_data.py) and [table_data.py](checks/table_data.py) wrote the data files. They are not trusted. Nine other files contain tables of a few cases that the kernel evaluates in place, such as the costs of the twelve kinds of ballot. The audit script lists all files that may contain a kernel evaluation and rejects any other.

## Where Lean departs from the paper

* The lemma on early outsiders, lem:outside, is proved by the shorter calculation described above, not by the word table and coefficient lists of the appendix.
* For three reported places the appendix finds the possible numbers of active names by maximizing over faces of a simplex. Lean completes squares instead. The nine polytopes and their data are the same.
* The four-voter test uses a shorter list of lotteries than the Python program.
* The rows of the table are proved by branch and bound. The original program enumerates all count vectors.
* The constant in the 1/n² rate is 1, and the constants in the stability theorem are explicit. The constant for three ranks near the bound is absolute but not given as a number, and neither is the electorate size after which thm_threefinite applies.

## Reading the checks

[CheckProofs](lean/CheckProofs.lean) checks standard axioms and required transitive dependencies for eighteen named results. It also rejects dependence on the three-place certificate predicate, its payoff theorem or its replay for the other seventeen roots. The common definitions share imports. The [record](records/dependencies.txt) counts project declarations reached from each root. [PaperTypes](lean/PaperTypes.lean) prints the [signatures and key definitions](records/statements.txt). A fresh run must match both records.

[CheckPaper](lean/CheckPaper.lean) does the same for the statements in Paper. It checks the axioms, finds the computations reached from each statement and compares them with a fixed list. It also checks that the older evaluator in Payoff and Replay is not imported. The [record](records/computations.txt) is its output.
