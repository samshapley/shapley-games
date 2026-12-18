# How much can Shapley uncertainty cancel?

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](../../Shapley/Uncertainty/)

In two normalized superadditive games, a player's marginal contributions attain a common minimum when that player comes first. Under a shared uniform order the variance of their sum is at least $2/(n+1)$ times the sum of the variances.

[Orders.lean](../../Shapley/Uncertainty/Orders.lean) defines variance as the expected squared deviation from the mean. It proves the probability of arriving first by relabeling players and derives the bound directly over uniform permutations in `OrderRisk.kargin`.

[Observations.lean](../../Shapley/Bonus/Observations.lean) connects these quantities to the payout rule of the [bonus paper](../bonus/). The theorem `Bonus.Games.variance` identifies variance computed by integration against the actual output measure with the permutation variance. Theorem `Bonus.Games.sharp` transfers optimality to those measures for every specified player.

[Subsets.lean](../../Shapley/Uncertainty/Subsets.lean) proves the bound separately in `MarginalRisk.kargin`. It centers contributions by the singleton payoff, then averages over each positive predecessor size. The empty contribution is zero after centering. The two proofs use their own probability formulas.

The inequality addresses [Kargin's 2003 Conjecture 4.1](https://arxiv.org/pdf/math/0303379#page=16). Theorem `OrderRisk.kargin_2005` proves the square-root version for standard deviations in [Kargin's journal proof, equation (27)](https://slavakargin.github.io/bu/assets/8d0af7641f34.pdf#page=9). Zero worth for the empty coalition matters. The telescoping equation (22) uses it implicitly. Theorem `OrderRisk.without_normalization` exhibits cancellation for every player count of at least two if only the disjoint-coalition inequality is imposed.

[Sharp.lean](../../Shapley/Uncertainty/Sharp.lean) shows that the exact coefficient under an arbitrary finite predecessor law depends on its closest attainable split. The special empty outcome has probability strictly between zero and one. [Realization.lean](../../Shapley/Uncertainty/Realization.lean) constructs a superadditive game for every admissible profile. The optimum is therefore attainable by actual games.

## The optimal constant

[Balance.lean](../../Shapley/Uncertainty/Balance.lean) scales the predecessor masses to integers. Bézout's identity supplies the residues for a closest split. The parity argument uses Pascal's identity and a divisibility theorem for binomial coefficients. [Shapley.lean](../../Shapley/Uncertainty/Shapley.lean) realizes the chosen counts by actual subsets. It proves the sharp coefficient and the exceptional imbalance when the player count is a power of two.

[Permutations.lean](../../Shapley/Uncertainty/Permutations.lean) derives the probability of each predecessor set by relabeling players and ranks. Theorem `sharp_orders` gives the optimum for a uniform random permutation. The notation uses `none` for the focal player and `some i` for each other player. The total number of players is one more than the parameter of `coefficient`.

[Labels.lean](../../Shapley/Uncertainty/Labels.lean) proves optimality and the convex bound at any specified player, with arbitrary player labels. [Witness.lean](../../Shapley/Uncertainty/Witness.lean) gives actual attaining games with positive combined individual variance. [Constants.lean](../../Shapley/Uncertainty/Constants.lean) checks the four exact rows of the table and proves that $2/(n+1)$ is the optimum exactly when $n\ge2$ is not a power of two.

### Which games attain the optimum?

[Separation.lean](../../Shapley/Uncertainty/Separation.lean), [Rigidity.lean](../../Shapley/Uncertainty/Rigidity.lean) and [OptimalPairs.lean](../../Shapley/Uncertainty/OptimalPairs.lean) give an additional equality criterion. Let $0<p<1$ be the probability of the empty set. On each outcome of positive probability subtract the player's singleton worth from the marginal.

* The two excesses must be scalar multiples of indicators of the two parts of a closest split of the nonempty mass.
* Unless there is only one nonempty outcome of positive probability, the two variances must agree.

Together these conditions are sufficient as well. The statement includes pairs with zero variance. Changing either excess on zero-mass outcomes leaves the equality test unchanged. The proof moves the shared part of the two excesses in both directions. Equality forces that overlap to have zero variance. The remaining equalities follow from tightness in the support bounds and optimal balance.

## Further cases

[Association.lean](../../Shapley/Uncertainty/Association.lean) proves the bound with coefficient one for increasing marginal contributions, by the FKG inequality and log-supermodularity of the Shapley weights. Theorem `convex_orders` applies it to supermodular games. [Coins.lean](../../Shapley/Uncertainty/Coins.lean) also proves the induction for independent bits and monotonicity of the conditional means. [Integral.lean](../../Shapley/Uncertainty/Integral.lean) evaluates the integral of a single predecessor probability and proves the covariance inequality for the conditional means. [Conditioning.lean](../../Shapley/Uncertainty/Conditioning.lean) combines them. This argument proves the mixture identity for every payoff function directly, without conditioning on an individual arrival time of probability zero.

[Several.lean](../../Shapley/Uncertainty/Several.lean) and [Families.lean](../../Shapley/Uncertainty/Families.lean) handle several games and characterize nonconstant equality by the existence of an equal-mass partition. The equality criterion concerns $0<p<1$. The weighted variance result in [Witness.lean](../../Shapley/Uncertainty/Witness.lean) covers $p=1$ as well, when every variance is zero. [Quotas.lean](../../Shapley/Uncertainty/Quotas.lean) constructs a normalized pair with nonnegative marginal contributions and complete cancellation. It checks both individual variances of $1/4$ in the two-player example.

[Exact examples](../../tests/check_marginals.py) check the split calculation for 2 through 12 players and enumerate small binary excess profiles. [Boundary tests](../../tests/check_boundaries.py) include the counterexample, a law with a zero-probability outcome, an unequal optimal split and triples of games. [Additional exact checks](../../tests/check_extensions.py) compare the equality criterion against the variance calculation on 9,567 weighted pairs and integrate the predecessor probabilities by polynomial expansion.
