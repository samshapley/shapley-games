# Credible punishment in the Aumann–Shapley repeated game

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](../../Shapley/Cooperation/)

Aumann and Shapley propose the intensity inequalities on [p. 407](https://math.huji.ac.il/raumann/pdf/Long-Term%20Competition.pdf#page=13) and question the boundary in their [correction on p. 409](https://math.huji.ac.il/raumann/pdf/Long-Term%20Competition.pdf#page=15). The argument here uses player-specific punishments and a restart after a renewed row deviation. See [Abreu's earlier manuscript](https://hdl.handle.net/11299/1767) for the general construction.

[Repeated.lean](../../Shapley/Cooperation/Repeated.lean) permits arbitrary probability kernels. The action menu is a subset of the unit interval containing zero and carries the induced measurable structure. Actions are simultaneous and independent given any public history. A `Chart` tests measurability on each fixed-length history space. The proof takes the limit of discounted finite-horizon returns. It checks every unilateral strategy at every history, including histories that have probability zero.

- `credible` proves the cap on intensity almost surely for each history.
- `equivalent` relates the recursive formulation to direct comparison of the limits of whole strategies.
- `criterion` proves necessity and sufficiency for the specified cooperative path. `binary_game` and `scaled_game` specialize it to the two menus.

[Histories.lean](../../Shapley/Cooperation/Histories.lean) proves that the chart condition is equivalent to measurability on the ordinary finite products of actions. Theorem `all_kernels` represents every family of Markov kernels on those products by a unique strategy. This includes distributions with no atoms.

[Lotteries.lean](../../Shapley/Cooperation/Lotteries.lean) gives a separate treatment for finite lotteries. The [exact tests](../../tests/check_cooperation.py) include the numerical example and unilateral changes in all three public states.

[Actions.lean](../../Shapley/Cooperation/Actions.lean) gives the infinite-horizon payoffs of the three-state strategy at every history. It proves strict profitability of the permanent deviation when the necessary intersection is empty, subject to the column player's best response and the initial cooperative column action. The endpoint example shows that replacing a menu by its closure can change feasibility. At the paper's numerical parameters, public intensity $0.014$ works and any column best response puts zero probability on intensity one at every history.

The theorem concerns subgame perfection with public observation of realized actions. A probability of using a binary punishment and a publicly observed fractional punishment need not have the same incentives.

## Infinite plays

The path-space version starts at any finite public history. [Streams.lean](../../Shapley/Cooperation/Streams.lean) uses the Ionescu–Tulcea construction to give a probability law on the entire sequence of realized actions. Conditional on a prefix, the next pair follows the product of the two strategies at that history. Slot zero initializes the construction. Round one uses slot one.

[Accounting.lean](../../Shapley/Cooperation/Accounting.lean) derives one step of the payoff recursion using Fubini's theorem. [Returns.lean](../../Shapley/Cooperation/Returns.lean) proves absolute summability on every play, integrability and equality between the expected infinite discounted sum and the limit of the recursive finite-horizon values. [Forever.lean](../../Shapley/Cooperation/Forever.lean) proves that the equilibrium prescriptions along the cooperative path are equivalent to cooperation forever with probability one.

[Equilibrium.lean](../../Shapley/Cooperation/Equilibrium.lean) compares these integrals for each player's entire strategy against every unilateral deviation, from every history. It proves the menu intersection criterion, both menu specializations and both recall thresholds in these terms.

## Supplement on one period of recall

[How much can one round of memory sustain?](recall.pdf) · [LaTeX](recall.tex) · [Exact tests](../../tests/check_recall.py)

In the binary game, restrict the equilibrium prescriptions to stationary functions of the last realized pair. Keep all unilateral deviations available. Pure prescriptions now require $\alpha p\ge 1+\alpha$. With private randomization a lower strength can work, up to a smaller cost ceiling. The construction needs mixing after just one of the four pairs.

- [Recall.lean](../../Shapley/Cooperation/Recall.lean) reduces this history-dependent payoff test to four Nash pairs of a common continuation game.
- [Threshold.lean](../../Shapley/Cooperation/Threshold.lean) derives the cost ceiling and solves for the two probabilities.
- [Necessity.lean](../../Shapley/Cooperation/Necessity.lean) shows when the row player must mix. [Construction.lean](../../Shapley/Cooperation/Construction.lean) proves `pure_boundary` and `boundary` in both directions.

### Matching the models

[Coins.lean](../../Shapley/Cooperation/Coins.lean) represents every binary probability kernel by a lottery at each history. [Transfer.lean](../../Shapley/Cooperation/Transfer.lean) identifies the payoff operators and best-response tests. A stationary prescription is represented by a unique table of probabilities.

[Stationary.lean](../../Shapley/Cooperation/Stationary.lean) derives both boundaries using whole-strategy discounted returns against arbitrary behavioral deviations. Only equilibrium play after the first round is constrained by the last pair. The initial choice is determined by the cooperative path. Theorem `must_mix` proves that in the intermediate strength range the row player randomizes after BR.

[RecallExample.lean](../../Shapley/Cooperation/RecallExample.lean) checks the probabilities $2/3,1/2$, both players' indifference, all eight continuation values and the exact cost ceiling $4/9$. [Patience.lean](../../Shapley/Cooperation/Patience.lean) proves the ratio formula and both limits as $\beta$ increases to one. It also gives the sharper limit $\sqrt{1-\beta}\,C(\beta)\to1/2$ for the mixed cost ceiling.

This supplement concerns observable actions. A public commitment to a probability would change what the players remember.
