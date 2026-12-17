# Who gets the bonus?

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](../../Shapley/Bonus/)

A team earns an additional amount whenever all its members participate. Suppose the payout lotteries before and after can be matched so that one member gets the entire increase. Each comparison can use a different matching. The main result shows that the payment laws across *all* games nevertheless admit a common implementation.

## Formal statements

- [Selector.lean](../../Shapley/Bonus/Selector.lean) formalizes bonus matching on an arbitrary probability space with Borel payouts. `representation_iff` gives the unique distribution on selectors. The proof transfers probabilities of finite events along successive changes. It separates the possible allocations by avoiding finitely many affine equations. The paper uses large binary dividends for the same purpose.
- [Quotas.lean](../../Shapley/Bonus/Quotas.lean) gives existence and uniqueness of dividend coordinates for normalized games. `good_iff` proves that a selector passes the quota tests exactly when it awards each coalition to its last member. The code uses ranks starting at zero. Its last step compares the sum of recipients' ranks with the largest attainable sum.
- [Orders.lean](../../Shapley/Bonus/Orders.lean) gives `orders` without symmetry and `characterization` with symmetry. The conclusion is equality of the joint payout distributions for every game. Symmetry is tested only on the game that counts pairs.

The conclusion identifies a common implementation. Particular matchings supplied for different pairs of games need not be mutually consistent.

## Further checks

[Finite tests](../../tests/check_marginals.py) enumerate all selectors through four players. For four players, 24 out of 20,736 pass. The program checks the signed changes and distances in the lower bound for 8 through 64 players.

The paper also gives bounds for inexact comparisons, restricted domains and examples. These additional statements have written arguments. The exact characterization is the focus of the Lean files.
