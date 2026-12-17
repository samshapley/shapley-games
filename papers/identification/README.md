# What can random marginal contributions reveal about a game?

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](../../Shapley/Identification/) · [Interactive example](eight-games.html)

A partition treats each group as one participant. The labels of the groups remain visible and the arrival order is hidden. All observations refer to exact probability laws.

[Groups.lean](../../Shapley/Identification/Groups.lean) proves `identification` and `classification`. It compares sums over every order of the same partition. Dividing both sides by the common number of orders gives the expectation. With equal means, equality of second raw moments is equivalent to equality of variances. Testing every real function on a finite collection of outcomes includes testing the indicator of any event.

The code uses twice the paper's residual. Its `DataAgree` condition fixes the grand total, the difference between each coalition and its complement, and all products of residuals on nested coalitions. This fixes magnitudes on the diagonal and relative signs on compatible splits.

[Components.lean](../../Shapley/Identification/Components.lean) identifies complementary coalitions and joins nested ones. Its quotient indexes the independent binary choices. Theorem `ambiguity` counts all compatible games. Theorem `core_unique` proves that at most one of them can have a nonempty core.

## Queries and maximum ambiguity

[Queries.lean](../../Shapley/Identification/Queries.lean) gives each active split a sign after fixing the two-block data. The proof expresses a single three-block second moment as a test of two signs. [Bits.lean](../../Shapley/Identification/Bits.lean) shows that each additional informative binary relation halves the number of sign assignments consistent with the zero transcript. For $r$ active splits in $c$ components, $r-c$ fixed queries suffice. The lower bound allows arbitrary binary transcripts, including adaptive ones. The paper gives the reduction of arbitrary block choices to the same two-sign test.

[Milner.lean](../../Shapley/Identification/Milner.lean) proves the intersecting-antichain bound using Kruskal–Katona and the local LYM inequality. [Extremal.lean](../../Shapley/Identification/Extremal.lean) applies it to the components and constructs a strictly increasing game attaining the bound. The player set has one distinguished player and $m$ other players.

## Recovery from separate supports

[Supports.lean](../../Shapley/Identification/Supports.lean) proves the error estimate $|S|\eta$ after a single global choice of orientation. It only needs a nearby observed edge for every reference edge of the same player. The formal separation test concerns four edges in two distinct directions. The proof checks square identities on pair and triple unanimity games. At zero error it gives exact recovery up to duality under the separation condition.

[Exact tests](../../tests/check_marginals.py) include 2,187 four-player games with fixed self-dual part, 50 five-player examples and 13,824 assignments of the increments of one separated three-player game. [Boundary tests](../../tests/check_boundaries.py) include noise attaining the estimate and the family that loses uniform continuity. The discussion of genericity and the limiting continuity argument in the paper are written proofs.
