# What can random marginal contributions reveal about a game?

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](../../Shapley/Identification/) · [Interactive example](eight-games.html)

A partition treats each group as one participant. The labels of the groups remain visible and the arrival order is hidden. All observations refer to exact probability laws.

[Groups.lean](../../Shapley/Identification/Groups.lean) proves `identification` and `classification`. It compares sums over every order of the same partition. Dividing both sides by the common number of orders gives the expectation. With equal means, equality of second raw moments is equivalent to equality of variances. [Moments.lean](../../Shapley/Identification/Moments.lean) proves the equivalence using probabilities of arbitrary events and centered variances.

The code uses twice the paper's residual. Its `DataAgree` condition fixes the grand total, the difference between each coalition and its complement, and all products of residuals on nested coalitions. This fixes magnitudes on the diagonal and relative signs on compatible splits.

[Components.lean](../../Shapley/Identification/Components.lean) identifies complementary coalitions and joins nested ones. Its quotient indexes the independent binary choices. Theorem `ambiguity` counts all compatible games. Theorem `core_unique` proves that at most one of them can have a nonempty core. [Graph.lean](../../Shapley/Identification/Graph.lean) constructs the graph on unordered active splits and identifies its connected components with that quotient. [Reversal.lean](../../Shapley/Identification/Reversal.lean) covers nonuniform reversal-invariant orders, means alone, active singleton splits, zero residuals and uniqueness under superadditivity.

## Queries and maximum ambiguity

[Queries.lean](../../Shapley/Identification/Queries.lean) gives each active split a sign after fixing the two-block data. The proof expresses a single three-block second moment as a test of two signs. [Bits.lean](../../Shapley/Identification/Bits.lean) shows that each additional informative binary relation halves the number of sign assignments consistent with the zero transcript. For $r$ active splits in $c$ components, $r-c$ fixed queries suffice. The lower bound allows arbitrary binary transcripts, including adaptive ones. [Two.lean](../../Shapley/Identification/Two.lean) proves what two-block means and variances determine and that one sign per component recovers the game. [Adaptive.lean](../../Shapley/Identification/Adaptive.lean) reduces any permitted three-block query to a binary answer, even when the next question or stopping decision depends on the preceding real responses.

[Milner.lean](../../Shapley/Identification/Milner.lean) proves the intersecting-antichain bound using Kruskal–Katona and the local LYM inequality. [Extremal.lean](../../Shapley/Identification/Extremal.lean) applies it to the components and constructs a strictly increasing game attaining the bound. [Maximum.lean](../../Shapley/Identification/Maximum.lean) transfers the maximum to any finite set of at least two labeled players and proves that every game in the attaining class is strictly increasing.

## Recovery from separate supports

[Supports.lean](../../Shapley/Identification/Supports.lean) proves the error estimate $|S|\eta$ after a single global choice of orientation. It only needs a nearby observed edge for every reference edge of the same player. The formal separation test concerns four edges in two distinct directions. The proof checks square identities on pair and triple unanimity games. At zero error it gives exact recovery up to duality under the separation condition.

[Exact tests](../../tests/check_marginals.py) include 2,187 four-player games with fixed self-dual part, 50 five-player examples and 13,824 assignments of the increments of one separated three-player game. [Boundary tests](../../tests/check_boundaries.py) include noise attaining the estimate and the family that loses uniform continuity. [Hausdorff.lean](../../Shapley/Identification/Hausdorff.lean) derives the bound from the paper's four-distinct-edge condition and the usual Hausdorff distance. The shift example attains $|S|\eta$ at every coalition relative to the original orientation and at the grand coalition for either orientation.

[Hyperplanes.lean](../../Shapley/Identification/Hyperplanes.lean) and [Generic.lean](../../Shapley/Identification/Generic.lean) work in the normalized game space. They give an open dense set on which the separation test holds up to a positive noise radius. The finite family of excluded hyperplanes can be larger than is necessary. A single proper hyperplane suffices for the generic grouped result. [Orders.lean](../../Shapley/Identification/Orders.lean) proves that the supports are exactly the ranges over permutations and that generically the two orientations are different.

## Errors in payment probabilities

This extension of Section 4 keeps the payment amounts exact. Suppose that for each player $i$ and real amount $z$ we are given a number within $r$ of the probability that player $i$ receives exactly $z$ under a uniform order. Include amounts with true probability zero. There is no separate observation of the total worth.

Each predecessor set of size $k$ arises in $k!(n-1-k)!$ of the $n!$ orders. The least probability of any possible payment is therefore bounded below by

$$
b_n=\frac{1}{n\binom{n-1}{\lfloor(n-1)/2\rfloor}}.
$$

Different sets can give the same amount, which only increases its probability. When $r<b_n/2$, keep exactly the amounts with reported probability above $b_n/2$. This recovers every support, for every game. For games in the open dense set of Section 4, it determines the game up to duality.

**Why the strict inequality matters.** Set $m=\lfloor(n-1)/2\rfloor$. Add one to the worth of every coalition with more than $m$ members. Choose the original game so that it and the modified game both lie in the open dense set. This is possible by intersecting two open dense sets, one a translate of the other.

Only increments with $m$ predecessors change. In each game, distinct edges of a player have distinct payments. A probability at a given amount can therefore gain or lose at most $b_n$. Mix the two joint payout distributions in equal proportions. Every probability in the resulting table is within $b_n/2$ of the corresponding probability for *both* games. Their grand totals differ by one, so the games cannot be equal or dual. With four players, each affected edge has probability $2/24$, giving the critical error $1/24$.

This threshold applies to the largest absolute error in individual payment probabilities. It gives no sample-size guarantee. Total variation controls this error, but the example only proves sharpness for the stated observation model.

- [Atoms.lean](../../Shapley/Bonus/Atoms.lean) and [EdgeMass.lean](../../Shapley/Bonus/EdgeMass.lean) relate the probability of a payment to its predecessor sets.
- [Decoding.lean](../../Shapley/Bonus/Decoding.lean) proves exact recovery below the threshold and gives a sufficient condition from the bonus paper's approximate tests.
- [Middle.lean](../../Shapley/Bonus/Middle.lean) and [Radius.lean](../../Shapley/Bonus/Radius.lean) construct the ambiguous pair and prove the exact threshold in `Bonus.Games.radius`. [Exact tests](../../tests/check_extensions.py) enumerate the joint distributions and their mixture through seven players.

## Examples and limits

[Examples.lean](../../Shapley/Identification/Examples.lean) checks complementary demands, the three-player empty-core example and the indistinguishable ungrouped quota laws. [Four.lean](../../Shapley/Identification/Four.lean) proves that the eight strictly increasing games exhaust the four-player class and that precisely the all-negative game admits a core allocation.

[Limit.lean](../../Shapley/Identification/Limit.lean) proves convergence to common observations and distance two in the sup norm under both orientations. The observation space uses the product uniformity of expectations of continuous functions for all labeled partitions. This includes bounded continuous tests for weak convergence. No inverse on games with an active singleton can give a uniform guarantee of recovery up to duality in that uniformity.
