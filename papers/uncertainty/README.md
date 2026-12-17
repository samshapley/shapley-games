# How much can Shapley uncertainty cancel?

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](../../Shapley/Uncertainty/)

In two superadditive games, a player's marginal contributions attain a common minimum when that player comes first. Under a shared uniform order the variance of their sum is at least $2/(n+1)$ times the sum of the variances.

[Orders.lean](../../Shapley/Uncertainty/Orders.lean) defines variance as the expected squared deviation from the mean. It proves the probability of arriving first by relabeling players and derives the bound directly over uniform permutations in `OrderRisk.kargin`.

[Subsets.lean](../../Shapley/Uncertainty/Subsets.lean) proves the bound separately in `MarginalRisk.kargin`. It centers contributions by the singleton payoff, then averages over each positive predecessor size. The empty contribution is zero after centering. The two proofs use their own probability formulas.

The inequality addresses [Kargin's 2003 Conjecture 4.1](https://arxiv.org/pdf/math/0303379#page=16). For the standard deviation formulation in the [later paper](https://doi.org/10.1142/S0219198905000685), take the square root of the variance coefficient.

The paper also determines a sharp coefficient, the exceptional powers of two and extensions. [Exact tests](../../tests/check_marginals.py) check the split calculation for 2 through 12 players and enumerate small binary excess profiles. The Lean entry points above concern the basic bound.
