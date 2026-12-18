# Who gets the bonus?

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](../../Shapley/Bonus/) · [Interactive example](four-players.html)

A team earns an additional amount whenever all its members participate. Suppose the payout lotteries before and after can be matched so that one member gets the entire increase. Each comparison can use a different matching. The main result shows that the payment laws across *all* games nevertheless admit a common implementation.

## Formal statements

[Games.lean](../../Shapley/Bonus/Games.lean) states both exact theorems with the input given by its coalition worths. The bonus directly changes the worth of every coalition containing the team. Relabeling acts on the output probability measure. The equivalence `coordinates` allows the proofs to use dividends internally.

[Observations.lean](../../Shapley/Bonus/Observations.lean) integrates with respect to the rule's own payout measure. It proves almost-sure efficiency, the Shapley mean and the exact variance bound from the [uncertainty paper](../uncertainty/). The [probability threshold](../identification/#errors-in-payment-probabilities) explains when individual probability reports still determine the sets of possible payments.

- [Selector.lean](../../Shapley/Bonus/Selector.lean) formalizes bonus matching on an arbitrary probability space with Borel payouts. `representation_iff` gives the unique distribution on selectors. The proof transfers probabilities of finite events along successive changes. It separates the possible allocations by avoiding finitely many affine equations. [Markers.lean](../../Shapley/Bonus/Markers.lean) also proves the binary construction in the paper. It gives an integer marker for any finite family of target games.
- [Quotas.lean](../../Shapley/Bonus/Quotas.lean) gives existence and uniqueness of dividend coordinates for normalized games. `good_iff` proves that a selector passes the quota tests exactly when it awards each coalition to its last member. The code uses ranks starting at zero. Its last step compares the sum of recipients' ranks with the largest attainable sum. [Counting.lean](../../Shapley/Bonus/Counting.lean) gives the paper's other proof, counting the teams of each size won by a player and descending through the ranks.
- [Orders.lean](../../Shapley/Bonus/Orders.lean) gives `orders` without symmetry and `characterization` with symmetry. The conclusion is equality of the joint payout distributions for every game. Symmetry is tested only on the game that counts pairs.

[Shares.lean](../../Shapley/Bonus/Shares.lean) computes the mean, proves linearity and efficiency, and checks equal expected shares on each team. [Three.lean](../../Shapley/Bonus/Three.lean) proves that the six columns in the worked example exhaust the orders. It computes the payouts, the mean, the one-third probability and the recipients of the extra ten.

## Imperfect matchings

[Stability.lean](../../Shapley/Bonus/Stability.lean) proves the upper bound for every Borel event in both directions. It uses event inequalities along each path. This avoids building conditional distributions for the whole diagram. The error from approximate symmetry enters only once. [Variation.lean](../../Shapley/Bonus/Variation.lean) defines total variation by the supremum of absolute probability differences. It constructs the average of the relabeled measures and proves the stated bound under that definition.

[Geometry.lean](../../Shapley/Bonus/Geometry.lean) separates the pairs of quotas in dividend coordinates. Changing one dividend can affect at most one pair and threshold. [Modification.lean](../../Shapley/Bonus/Modification.lean) constructs the non-order selectors. It checks that each fails voting at the upper quota of its pair and leaves all quotas outside the pair unchanged. They exchange the top two ranks in the pair-counting game.

[Lower.lean](../../Shapley/Bonus/Lower.lean) gives the full lower example in Section 5 for every player count of at least eight. It proves the three other tests exactly, constructs the imperfect matching, and exhibits a measurable event with the stated discrepancy. In combination the two bounds determine the growth rate in the number of players. [Rate.lean](../../Shapley/Bonus/Rate.lean) defines the worst error as a supremum over rules and games. With the other tests exact and $n\ge8$, it lies between $\min(1,n2^n\epsilon/120)$ and $\min(1,3n2^n\epsilon)$. The best prefactor remains open here. [Outliers.lean](../../Shapley/Bonus/Outliers.lean) constructs a counterexample to any bound on mean error from the probability tests alone. At any positive failure probability, the expected payment on a single fixed unit dividend can be arbitrarily large.

### Several games on a common probability space

[Gluing.lean](../../Shapley/Bonus/Gluing.lean) uses a regular conditional distribution to extend a draw while preserving all previous observations. [Paths.lean](../../Shapley/Bonus/Paths.lean) and [Simultaneous.lean](../../Shapley/Bonus/Simultaneous.lean) sample the paths from an auxiliary game and bound the probability that no single order accounts for all the outcomes.

[Joint.lean](../../Shapley/Bonus/Joint.lean) gives a further consequence. For any finite set of $k$ target games, there **exists** a coupling of their prescribed laws whose total variation distance from the joint payout obtained from one uniform order is at most

$$
\bigl(2(k+n)+3\bigr)(2^n-1)\epsilon+n\gamma+\delta .
$$

Putting $k=1$ gives Proposition 3. A different joint law chosen in advance can have the same marginals and fail this bound.

## Examples and scope

[Finite tests](../../tests/check_marginals.py) enumerate all selectors through four players. For four players, 24 out of 20,736 pass. The program checks the signed changes and distances in the lower bound for 8 through 64 players. [Boundary tests](../../tests/check_boundaries.py) check threshold activation, marker decoding and the one-unit counterexample.

[Parity.lean](../../Shapley/Bonus/Parity.lean) shows that weighting even and odd orders differently preserves every player's individual distribution for every game with at least four players. A full-support example gives even orders three times the mass of odd ones. This gives a counterexample to the necessity direction in [Raut, Theorem 1](https://lakshmiraut.github.io/publication/workpaper/2003-01-01_symmetry_axiom_and_haar_measur_unpublished/2003-01-01_Symmetry_Axiom_and_Haar_Measur_unpublished.pdf#page=15). The theorem there concerns expected payments. Here symmetry of the joint payments in one game is decisive.

[Monotone.lean](../../Shapley/Bonus/Monotone.lean) extends the rule from games that are increasing with inclusion. It proves the extension is unique and gives the uniform-order characterization from tests on that domain alone. [Grid.lean](../../Shapley/Bonus/Grid.lean) and [Integer.lean](../../Shapley/Bonus/Integer.lean) prove both exact theorems for integral games and positive integer bonuses. They show integral worths are equivalent to integral dividends. The rule is unconstrained off that domain and has a unique extension satisfying the exact tests on all real games. [Units.lean](../../Shapley/Bonus/Units.lean) constructs a rule passing every one-unit test for any population of at least two players. It rules out any matching of one larger batch.

[Tilt.lean](../../Shapley/Bonus/Tilt.lean) constructs the probability rules for all parity weights, counts the missing rank vectors when only even orders are used and proves that only zero tilt preserves the joint symmetry test. [Relabel.lean](../../Shapley/Bonus/Relabel.lean), [Endpoints.lean](../../Shapley/Bonus/Endpoints.lean) and [Independent.lean](../../Shapley/Bonus/Independent.lean) check the independent selector example, including the positive probability of a payment of minus two.

[Ownership.lean](../../Shapley/Bonus/Ownership.lean) proves the core guarantee, the mean share of each object and the lack of any uniform bound on the discrepancy for an intact batch. It also uses the identification paper to show that exact grouped observations recover the number of objects belonging to each team of owners.
