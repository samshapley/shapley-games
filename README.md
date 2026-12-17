# Shapley games

Four working papers on marginal contributions and repeated cooperation. Each paper has a mathematical proof, a Lean 4 formalization of its central result and reproducible examples. Independent review and priority checks remain open.

| Paper | Main question | Proofs |
| --- | --- | --- |
| [Who gets the bonus?](papers/bonus/paper.pdf) | When does a rule for a single bonus force a common random order for every game? | [Argument and scope](papers/bonus/) · [Lean](Shapley/Bonus/) |
| [What can random marginal contributions reveal about a game?](papers/identification/paper.pdf) | What survives when the arrival order is hidden, even if we can group players? | [Argument and scope](papers/identification/) · [Lean](Shapley/Identification/) |
| [How much can Shapley uncertainty cancel?](papers/uncertainty/paper.pdf) | How small can the variance of a player's combined marginal contribution be? | [Argument and scope](papers/uncertainty/) · [Lean](Shapley/Uncertainty/) |
| [Credible punishment in the Aumann–Shapley repeated game](papers/cooperation/paper.pdf) | Which observable punishment levels can sustain cooperation? | [Argument and scope](papers/cooperation/) · [Lean](Shapley/Cooperation/) |

## Start with four players

Eight games have the same distribution of marginal payouts under **all 15 partitions**. Only one has a stable division of the total worth. Download [the interactive example](papers/identification/eight-games.html) and open it locally. Switch any pair of complementary coalition values from 3 to 5 to see why the core disappears.

## Reproduce the results

With [Elan](https://github.com/leanprover/elan), Make and Python 3.10 or newer, run these commands from the repository root.

```sh
lake exe cache get
make verify
```

[Verification guide](VERIFY.md) covers the toolchain, formal statements, checks and limitations. Run `make tests` for just the exact calculations. Run `make papers` with [Tectonic](https://tectonic-typesetting.github.io/) to rebuild the PDFs.

## Research status

The first three papers study the distribution behind Shapley's expected marginal contribution. The fourth revisits a specific question in Aumann and Shapley. The papers credit their mathematical sources. OpenAI Codex developed the arguments and wrote the drafts, formalizations and tests. The repository contains research drafts and makes no claim of first discovery or journal acceptance.
