# Credible punishment in the Aumann–Shapley repeated game

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](../../Shapley/Cooperation/)

Aumann and Shapley propose the intensity inequalities on [p. 407](https://math.huji.ac.il/raumann/pdf/Long-Term%20Competition.pdf#page=13) and question the boundary in their [correction on p. 409](https://math.huji.ac.il/raumann/pdf/Long-Term%20Competition.pdf#page=15). The argument here uses player-specific punishments and a restart after a renewed row deviation. See [Abreu's earlier manuscript](https://hdl.handle.net/11299/1767) for the general construction.

[Repeated.lean](../../Shapley/Cooperation/Repeated.lean) permits arbitrary probability kernels. The action menu is a subset of the unit interval containing zero and carries the induced measurable structure. Actions are simultaneous and independent given any public history. A `Chart` tests measurability on each fixed-length history space. The proof takes the limit of discounted finite-horizon returns. It checks every unilateral strategy at every history, including histories that have probability zero.

- `credible` proves the cap on intensity almost surely for each history.
- `equivalent` relates the recursive formulation to direct comparison of the limits of whole strategies.
- `criterion` proves necessity and sufficiency for the specified cooperative path. `binary_game` and `scaled_game` specialize it to the two menus.

[Histories.lean](../../Shapley/Cooperation/Histories.lean) proves that the chart condition is equivalent to measurability on the ordinary finite products of actions. Theorem `all_kernels` represents every family of Markov kernels on those products by a unique strategy. This includes distributions with no atoms.

[Lotteries.lean](../../Shapley/Cooperation/Lotteries.lean) gives a separate treatment for finite lotteries. The [exact tests](../../tests/check_cooperation.py) include the numerical example and unilateral changes in all three public states.

The theorem concerns subgame perfection with public observation of realized actions. A probability of using a binary punishment and a publicly observed fractional punishment need not have the same incentives.

## Supplement on one period of recall

[How much can one round of memory sustain?](recall.pdf) · [LaTeX](recall.tex) · [Exact tests](../../tests/check_recall.py)

In the binary game, restrict the equilibrium prescriptions to stationary functions of the last realized pair. Keep all unilateral deviations available. Pure prescriptions now require $\alpha p\ge 1+\alpha$. With private randomization a lower strength can work, up to a smaller cost ceiling. The construction needs mixing after just one of the four pairs.

- [Recall.lean](../../Shapley/Cooperation/Recall.lean) reduces this history-dependent payoff test to four Nash pairs of a common continuation game.
- [Threshold.lean](../../Shapley/Cooperation/Threshold.lean) derives the cost ceiling and solves for the two probabilities.
- [Necessity.lean](../../Shapley/Cooperation/Necessity.lean) shows when the row player must mix. [Construction.lean](../../Shapley/Cooperation/Construction.lean) proves `pure_boundary` and `boundary` in both directions.

This supplement concerns observable actions. A public commitment to a probability would change what the players remember.
