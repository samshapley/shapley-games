# Who gets the bonus?

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](../../Shapley/Bonus/) · [Interactive example](four-players.html)

A team earns an additional amount whenever all its members participate. Suppose the payout lotteries before and after can be matched so that one member gets the entire increase. Each comparison can use a different matching. The main result shows that the payment laws across *all* games nevertheless admit a common implementation.

## Formal statements

- [Selector.lean](../../Shapley/Bonus/Selector.lean) formalizes bonus matching on an arbitrary probability space with Borel payouts. `representation_iff` gives the unique distribution on selectors. The proof transfers probabilities of finite events along successive changes. It separates the possible allocations by avoiding finitely many affine equations. The paper uses large binary dividends for the same purpose.
- [Quotas.lean](../../Shapley/Bonus/Quotas.lean) gives existence and uniqueness of dividend coordinates for normalized games. `good_iff` proves that a selector passes the quota tests exactly when it awards each coalition to its last member. The code uses ranks starting at zero. Its last step compares the sum of recipients' ranks with the largest attainable sum.
- [Orders.lean](../../Shapley/Bonus/Orders.lean) gives `orders` without symmetry and `characterization` with symmetry. The conclusion is equality of the joint payout distributions for every game. Symmetry is tested only on the game that counts pairs.

The conclusion identifies a common implementation. Particular matchings supplied for different pairs of games need not be mutually consistent.

## Imperfect matchings

[Stability.lean](../../Shapley/Bonus/Stability.lean) proves the upper bound for every Borel event in both directions. It uses event inequalities along each path. This avoids building conditional distributions for the whole diagram. The error from approximate symmetry enters only once.

[Geometry.lean](../../Shapley/Bonus/Geometry.lean) separates the pairs of quotas in dividend coordinates. Changing one dividend can affect at most one pair and threshold. [Modification.lean](../../Shapley/Bonus/Modification.lean) constructs the non-order selectors. It checks that each fails voting at the upper quota of its pair and leaves all quotas outside the pair unchanged. They exchange the top two ranks in the pair-counting game.

[Lower.lean](../../Shapley/Bonus/Lower.lean) gives the full lower example in Section 5 for every player count of at least eight. It proves the three other tests exactly, constructs the imperfect matching, and exhibits a measurable event with the stated discrepancy. In combination the two bounds determine the growth rate in the number of players. The best numerical prefactor remains open here.

## Examples and scope

[Finite tests](../../tests/check_marginals.py) enumerate all selectors through four players. For four players, 24 out of 20,736 pass. The program checks the signed changes and distances in the lower bound for 8 through 64 players. [Boundary tests](../../tests/check_boundaries.py) check threshold activation, marker decoding and the one-unit counterexample.

[Parity.lean](../../Shapley/Bonus/Parity.lean) shows that weighting even and odd orders differently preserves every player's individual distribution for every game with at least four players. A full-support example gives even orders three times the mass of odd ones. This gives a counterexample to the necessity direction in [Raut, Theorem 1](https://lakshmiraut.github.io/publication/workpaper/2003-01-01_symmetry_axiom_and_haar_measur_unpublished/2003-01-01_Symmetry_Axiom_and_Haar_Measur_unpublished.pdf#page=15). The theorem there concerns expected payments. Here symmetry of the joint payments in one game is decisive.

[Monotone.lean](../../Shapley/Bonus/Monotone.lean) extends the rule from games that are increasing with inclusion. It proves the extension is unique and gives the uniform-order characterization from tests on that domain alone. The independent selector example, integer restriction and ownership application have written arguments. The formal game coordinates are real-valued.
