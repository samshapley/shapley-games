# Shapley games

Four working papers and a supplement by Samuel Shapley on marginal contributions and repeated cooperation. The [proof guide](VERIFY.md) links the results and worked examples to their Lean 4 statements. Independent review and priority checks remain open.

| Paper | Main question | Proofs |
| --- | --- | --- |
| [Who gets the bonus?](papers/bonus/paper.pdf) | When does a rule for a single bonus force a common random order for every game? | [Argument and scope](papers/bonus/) · [Lean](Shapley/Bonus/) |
| [What can random marginal contributions reveal about a game?](papers/identification/paper.pdf) | What survives when the arrival order is hidden, even if we can group players? | [Argument and scope](papers/identification/) · [Lean](Shapley/Identification/) |
| [How much can Shapley uncertainty cancel?](papers/uncertainty/paper.pdf) | How small can the variance of a player's combined marginal contribution be? | [Argument and scope](papers/uncertainty/) · [Lean](Shapley/Uncertainty/) |
| [Credible punishment in the Aumann–Shapley repeated game](papers/cooperation/paper.pdf) | Which observable punishment levels can sustain cooperation? | [Argument and scope](papers/cooperation/) · [Lean](Shapley/Cooperation/) |

The cooperation paper has a [supplement on one period of recall](papers/cooperation/recall.pdf). It gives exact thresholds for pure and mixed prescriptions when only the last pair of actions guides the next move.

## Further results in Lean

For four players, knowing each payment probability to within **strictly less than 1/24** recovers the exact sets of possible payments. At 1/24 two generic games can fit the same data. This assumes the payment amounts are read exactly. The [general threshold and proof](papers/identification/#errors-in-payment-probabilities) connect the bonus and identification papers.

The [joint payout bound](Shapley/Bonus/Joint.lean) couples a finite list of games to a common order experiment. The [variance equality criterion](Shapley/Uncertainty/OptimalPairs.lean) describes all pairs attaining the sharp two-game bound. The [infinite-play formulation](papers/cooperation/#infinite-plays) gives the cooperation and recall thresholds directly in expected discounted payoffs.

## Start with four players

Download either example and open it in a browser. Both work offline.

- [Who gets the bonus?](papers/bonus/four-players.html) Choose a team, set a reward and step through the 24 orders. Favor even orders and watch the joint probabilities change while each player's payment distribution stays the same.
- [Eight games, one observation](papers/identification/eight-games.html) All eight games have identical grouped payout laws under **all 15 partitions**. Only one has a stable division of the total worth. Start with all pairs worth 3 and set any two complementary pairs to 5 to see why the core disappears.

## Reproduce the results

With [Elan](https://github.com/leanprover/elan), Make and Python 3.10 or newer, run these commands from the repository root.

```sh
lake exe cache get
make verify
```

[Verification guide](VERIFY.md) covers the toolchain, formal statements, checks and limitations. Run `make tests` for just the exact calculations. Run `make papers` with [Tectonic](https://tectonic-typesetting.github.io/) to rebuild the PDFs.

## Research status

The first three papers study the distribution behind Shapley's expected marginal contribution. The fourth revisits a specific question in Aumann and Shapley. The papers credit their mathematical sources. OpenAI Codex developed the arguments and wrote the drafts, formalizations and tests. The repository contains research drafts and makes no claim of first discovery or journal acceptance.
