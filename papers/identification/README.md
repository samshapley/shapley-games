# What can random marginal contributions reveal about a game?

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](../../Shapley/Identification/) · [Interactive example](eight-games.html)

A partition treats each group as one participant. The labels of the groups remain visible and the arrival order is hidden. All observations refer to exact probability laws.

[Groups.lean](../../Shapley/Identification/Groups.lean) proves `identification` and `classification`. It compares sums over every order of the same partition. Dividing both sides by the common number of orders gives the expectation. With equal means, equality of second raw moments is equivalent to equality of variances. Testing every real function on a finite collection of outcomes includes testing the indicator of any event.

The code uses twice the paper's residual. Its `DataAgree` condition fixes the grand total, the difference between each coalition and its complement, and all products of residuals on nested coalitions. This fixes magnitudes on the diagonal and relative signs on compatible splits.

[Components.lean](../../Shapley/Identification/Components.lean) identifies complementary coalitions and joins nested ones. Its quotient indexes the independent binary choices. Theorem `ambiguity` counts all compatible games. Theorem `core_unique` proves that at most one of them can have a nonempty core.

The paper also derives query complexity, an extremal bound and a separate reconstruction theorem for individual supports. [Exact tests](../../tests/check_marginals.py) include 2,187 four-player games with fixed self-dual part, 50 five-player examples and 13,824 assignments of the increments of one separated three-player game.
