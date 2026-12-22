# Four ranks suffice for optimal additive distortion

Joshua Nunley · Verification companion to the paper [arXiv:2612.27412](https://arxiv.org/abs/2612.27412). The manuscript is distributed separately.

How much social welfare can be lost when voters report only rankings? Suppose each voter's nonnegative utilities sum to at most one, and measure the loss in mean utility. The sharp worst-case bound over all electorates is

$$
\gamma = 0.27830159364469\ldots, \qquad 5\gamma^5+42\gamma^4+5348\gamma^3+93960\gamma^2-1728\gamma-6912=0.
$$

A voting rule that reads only each voter's first four ranks attains it. Complete rankings cannot improve the bound, and three ranks are not enough.

| Question | Start here | What is established in Lean |
|---|---|---|
| What is the sharp bound? | [uniform_thresholds](lean/Thresholds.lean) | γ is the exact threshold for full rankings and for every ballot length of at least four, whether utilities sum to one or to at most one. |
| Does it depend on the number of candidates? | [sharp_electorates](lean/Voters.lean) | The same threshold holds for each fixed number of candidates at least three, over all electorate sizes. |
| Which rule attains it? | [Program.rule](lean/ProgramRule.lean) | Every minimizing lottery of the sparse linear program has loss at most γ. |
| Can three ranks do as well? | [Gap.value](lean/ThreeGap.lean) | No. Three voters and five candidates give a loss of exactly 2/7. |
| Is 2/7 the worst case for three ranks? | [Cells.payoff](lean/Payoff.lean) | In part. Lean proves what an exact integer test implies. The rest of the upper bound is a written argument. |

[Proof guide](PROOFS.md) · [Run and audit](VERIFY.md) · [Module order](lean/modules.txt) · [Lean statements](records/statements.txt) · [Dependency audit](records/dependencies.txt) · [Lean and kernel record](records/lean.log) · [Exact checks](records/checks.log)

## Reproduce the checks

Use Python 3.12, a C++17 compiler, Git and [elan](https://github.com/leanprover/elan). From the repository root run

```sh
python3 -B verify.py example
python3 -B verify.py archive
python3 -B verify.py all
```

The first command works through one small calculation. The second reruns the exact integer and rational checks without Lean. The third also builds the 53 Lean modules, checks their axioms and statements, and replays them through the Lean kernel. [VERIFY.md](VERIFY.md) lists the other modes and the pinned versions.

The optional [numerical example](examples/four_ranks.py) of the voting rule uses SciPy and plays no part in the proof.

## Limits

This is a partial Lean verification of the paper. These results still rely on written arguments:

* the full upper bound of 2/7 for three reported ranks, including the step that covers every rival lottery by the nine hulls
* the classifications for a fixed number of voters, including the statement for at least 35 voters
* the stability results, the rounding rate and the optimality claims for individual rows of the finite table.

Running time, numerical solver tolerances and random sampling are outside the formal proof.

## Provenance

The files [checks/additive.py](checks/additive.py), [checks/additive_counts.cpp](checks/additive_counts.cpp), [examples/four_ranks.py](examples/four_ranks.py) and [results/additive.csv](results/additive.csv) are byte for byte the ones linked from version 1 of the arXiv paper.

Joshua Nunley directed the research. OpenAI Codex developed the mathematical arguments, the Lean proofs and the verification programs, and wrote the proof guides. Claude reorganized the guides for this repository. The reviews so far were automated. Independent human verification of the proofs remains outstanding.
