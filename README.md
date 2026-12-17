# Shapley games

Four working papers on marginal contributions and repeated cooperation. Each paper has a mathematical proof, a Lean 4 formalization of its central result and reproducible examples. Independent review and priority checks remain open.

| Paper | Main question | Proofs |
| --- | --- | --- |
| [Who gets the bonus?](papers/bonus/paper.pdf) | When does a rule for a single bonus force a common random order for every game? | [Argument and scope](papers/bonus/) · [Lean](Shapley/Bonus/) |
| [What can random marginal contributions reveal about a game?](papers/identification/paper.pdf) | What survives when the arrival order is hidden, even if we can group players? | [Argument and scope](papers/identification/) · [Lean](Shapley/Identification/) |
| [How much can Shapley uncertainty cancel?](papers/uncertainty/paper.pdf) | How small can the variance of a player's combined marginal contribution be? | [Argument and scope](papers/uncertainty/) · [Lean](Shapley/Uncertainty/) |
| [Credible punishment in the Aumann–Shapley repeated game](papers/cooperation/paper.pdf) | Which observable punishment levels can sustain cooperation? | [Argument and scope](papers/cooperation/) · [Lean](Shapley/Cooperation/) |

The cooperation paper has a [supplement on one period of recall](papers/cooperation/recall.pdf). It gives exact thresholds for pure and mixed prescriptions when only the last pair of actions guides the next move.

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
