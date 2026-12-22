# Four ranks suffice for optimal additive distortion

Joshua Nunley · Verification companion to the paper [arXiv:2612.27412](https://arxiv.org/abs/2612.27412). The manuscript is distributed separately.

How much social welfare can be lost when voters report only rankings? Suppose each voter's nonnegative utilities sum to at most one, and measure the loss in mean utility. The sharp worst-case bound over all electorates is

$$
\gamma = 0.27830159364469\ldots, \qquad 5\gamma^5+42\gamma^4+5348\gamma^3+93960\gamma^2-1728\gamma-6912=0.
$$

A voting rule that reads only each voter's first four ranks attains it. Complete rankings cannot improve the bound, and three ranks are not enough.

Every theorem, proposition, lemma and corollary of the paper is proved in Lean 4. [Paper.lean](lean/Paper.lean) restates the claims in 44 theorems, in the order of the paper and under its labels.

| Question | Start here | What is established in Lean |
|---|---|---|
| What is the sharp bound? | [thm_sharp](lean/Paper.lean) | γ is the sharp bound for full rankings and for every ballot length of at least four, whether utilities sum to one or to at most one. |
| Does it depend on the number of candidates? | [thm_sharp](lean/Paper.lean) | No. For every number of voters the worst case is the same for all fields of at least three candidates, and it is within 1/n² of γ. |
| Which rule attains it? | [algorithm_one](lean/Paper.lean) | Every minimizing lottery of the sparse linear program is optimal for the reported profile, and its loss is at most γ. |
| When are four ranks as good as full rankings? | [thm_sharp](lean/Paper.lean) | For every electorate of at least 35 voters, not only in the worst case over all sizes. |
| What do bad elections look like? | [thm_structure, thm_stab](lean/Paper.lean) | Three names lead, the optimal lottery is unique with a closed formula, and the ballots are close to one explicit distribution. |
| How much do shorter ballots cost? | [thm_short, thm_three](lean/Paper.lean) | The bounds are 1/2, 1/3 and 2/7 for one, two and three ranks. The profiles that reach 2/7 are listed exactly. |

[Proof guide](PROOFS.md) · [Run and audit](VERIFY.md) · [Module order](lean/modules.txt) · [Lean statements](records/statements.txt) · [Dependency audit](records/dependencies.txt) · [Computations used](records/computations.txt) · [Lean and kernel record](records/lean.log) · [Exact checks](records/checks.log)

## Computer-assisted steps

Six finite computations enter the proofs. Lean's kernel evaluates all of them, so they use no compiled code, no external program and no axiom beyond the three standard ones. Each test is a short Lean statement, and a separate theorem says what it implies.

| Name | What is evaluated | The test | What it gives | Used by |
|---|---|---|---|---|
| hulls | [PlaceData1 to 9](lean/PlaceData1.lean) | [Certified](lean/PlaceCost.lean) | [covered](lean/PlaceSort.lean): one ballot with three ranks costs at most 2/7 | the 2/7 bound and its equality cases |
| fourVoters | [sorted_check](lean/FourVoterCheck.lean) | [Fits](lean/FourVoterCheck.lean) | [four_voters](lean/FourVoters.lean): the worst case for four voters is 3/11 | electorates of four voters |
| rounding | [close_check](lean/SmallCheck.lean) | [Close](lean/SmallCheck.lean) | [rounding](lean/SmallRounding.lean) for fewer than 256 voters | the 1/n² rate |
| gap | [closer_check](lean/SmallCheck.lean) | [Closer](lean/SmallCheck.lean) | [finite_gap](lean/SmallRounding.lean) for 35 to 255 voters | the statement for 35 voters |
| box | [box_check](lean/WholeCount.lean) | [Settled](lean/WholeCount.lean) | [minimizers](lean/WholeCount.lean): the best whole counts are unique | three ranks with 3t+1 or 3t+2 voters |
| rows | [TableRows1 to 6](lean/TableRows1.lean) | [Row.Good](lean/TableRow.lean) | [table_exact](lean/Table.lean): the exact worst case for 3 to 100 voters | the table only |

[CheckPaper.lean](lean/CheckPaper.lean) lists the computations used by each of the 44 statements. Lean recomputes the list from the finished proofs and stops if it is wrong. Of these, 29 use none, including the structure theorem and both directions of the stability theorem. [PROOFS.md](PROOFS.md#the-six-computations) explains how each computation enters its proof.

## Reproduce the checks

Use Python 3.12, a C++17 compiler, Git and [elan](https://github.com/leanprover/elan). From the repository root run

```sh
python3 -B verify.py example
python3 -B verify.py archive
python3 -B verify.py all
```

The first command works through one small calculation. The second reruns the exact integer and rational checks without Lean. The third also builds the 126 Lean modules, checks their axioms, statements and use of computations, and replays them through the Lean kernel. [VERIFY.md](VERIFY.md) lists the other modes and the pinned versions.

The optional [numerical example](examples/four_ranks.py) of the voting rule uses SciPy and plays no part in the proof.

## Limits

These parts of the paper are not formalized:

* running time, including the polynomial bound and the count of nonzero entries in the linear program
* numerical solver tolerances, random sampling and the SciPy example.

Some Lean proofs take a different route from the paper. The appendix tables of coefficients are checked by the Python programs and are not used in Lean. [PROOFS.md](PROOFS.md#where-lean-departs-from-the-paper) lists the differences.

## Provenance

The files [checks/additive.py](checks/additive.py), [checks/additive_counts.cpp](checks/additive_counts.cpp), [examples/four_ranks.py](examples/four_ranks.py) and [results/additive.csv](results/additive.csv) are byte for byte the ones linked from version 1 of the arXiv paper.

Joshua Nunley directed the research. OpenAI Codex developed the mathematical arguments, wrote the proofs in the paper and the verification programs, and wrote the first 53 Lean modules. Claude (Anthropic) formalized the remaining statements in Lean, working from those written proofs. That is 73 of the 126 modules, from Loss to Paper in the [module order](lean/modules.txt) and CheckPaper, and 15 of the 73 are data files generated by scripts. Claude also extended the audit script and revised the guides.

The reviews so far were automated. Independent human verification of the proofs remains outstanding.
