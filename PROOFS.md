# Proof guide: the universal threshold and the four-rank rule

## What to read first

Open [Thresholds.lean](lean/Thresholds.lean) and the [printed statements](records/statements.txt). Under the namespace FourRanks.Core.Insert, **uniform_thresholds** packages the following claims about the paper's theorem on sharp additive distortion.

* The number γ is positive, satisfies $5x^5+42x^4+5348x^3+93960x^2-1728x-6912=0$, and is the only positive root. Its enclosure has endpoints $27830159364469009/10^{17}$ and $27830159364469010/10^{17}$.
* For every real b, a bound of b for all positive numbers of voters and at least two candidates is possible exactly when $b\ge\gamma$. This holds for full rankings and separately for each prefix length of at least four.
* Three places fail this test at γ on five candidates. [Gap.value](lean/ThreeGap.lean) gives the exact profile value $2/7$ for the three equally weighted ballots ADE, BDE, CDE. The rival and winner lotteries both use $(2,2,2,1,0)/7$. The two omitted names contribute $1/4$ against one another. Every row except E pays $2/7$ against this lottery. E pays $4/21$. Every column except E charges $2/7$ and E charges $5/14$. The formal proof computes those five rows and columns from the ballot definition.
* [sharp_electorates](lean/Voters.lean) also gives the sharp threshold separately for every fixed number of candidates at least three, taking the supremum over electorate sizes. It does not imply equality of worst cases separately at each voter count.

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

## Reading the checks

[CheckProofs](lean/CheckProofs.lean) checks standard axioms and required transitive dependencies for eighteen named results. It also rejects dependence on the three-place certificate predicate, its payoff theorem or its replay for the other seventeen roots. The common definitions share imports. The [record](records/dependencies.txt) counts project declarations reached from each root. [PaperTypes](lean/PaperTypes.lean) prints the [signatures and key definitions](records/statements.txt). A fresh run must match both records. The [verification guide](VERIFY.md) distinguishes the separate finite calculations and the remaining written arguments.
