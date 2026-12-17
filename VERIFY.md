# Verification guide

## What the checks establish

The [root module](Shapley.lean) imports every research module and asks Lean for the axioms used by the principal results. The proof of a Lean declaration concerns its exact definitions and assumptions. Each paper directory explains their relation to the manuscript, including additional results with written proofs.

| Result | Entry point |
| --- | --- |
| One law on dividend selectors | [`Bonus.representation_iff`](Shapley/Bonus/Selector.lean) |
| Quota tests and order selectors | [`Bonus.good_iff`](Shapley/Bonus/Quotas.lean) |
| Random orders and the uniform allocation law | [`Bonus.orders` and `Bonus.characterization`](Shapley/Bonus/Orders.lean) |
| Tests restricted to monotone games | [`Bonus.Restricted.extension` and `characterization`](Shapley/Bonus/Monotone.lean) |
| Order laws with identical individual marginals | [`Bonus.Parity.individual` and `witness`](Shapley/Bonus/Parity.lean) |
| Error under imperfect matchings | [`Bonus.Stability.stability`](Shapley/Bonus/Stability.lean) |
| A family attaining the lower bound | [`Bonus.Sharpness.sharpness`](Shapley/Bonus/Lower.lean) |
| Grouped observations and compatible splits | [`Identification.identification` and `Identification.classification`](Shapley/Identification/Groups.lean) |
| Component count and core feasibility | [`Identification.ambiguity` and `Identification.core_unique`](Shapley/Identification/Components.lean) |
| Exact query count and remaining bits | [`Identification.queries` and `Identification.remaining`](Shapley/Identification/Queries.lean) |
| Largest possible ambiguity | [`Identification.Extremal.extremal`](Shapley/Identification/Extremal.lean) |
| Recovery from individual supports, with noise | [`Identification.Cube.recovery` and `exact_recovery`](Shapley/Identification/Supports.lean) |
| Kargin's inequality under uniform orders | [`OrderRisk.kargin`](Shapley/Uncertainty/Orders.lean) |
| Standard deviation and the unnormalized counterexample | [`OrderRisk.kargin_2005` and `OrderRisk.without_normalization`](Shapley/Uncertainty/Orders.lean) |
| Optimal coefficient for any finite predecessor law | [`Risk.Law.sharp_games`](Shapley/Uncertainty/Realization.lean) |
| Kargin's inequality via predecessor sets | [`MarginalRisk.kargin`](Shapley/Uncertainty/Subsets.lean) |
| Exact split and exceptional player counts | [`Risk.Balance.integer_balance`](Shapley/Uncertainty/Balance.lean) and [`delta_power`](Shapley/Uncertainty/Shapley.lean) |
| Sharp constant for random orders and bound for convex games | [`Risk.Balance.sharp_orders` and `convex_orders`](Shapley/Uncertainty/Permutations.lean) |
| Several games and nonconstant equality | [`Risk.Law.many_games` and `equality_games`](Shapley/Uncertainty/Families.lean) |
| Behavioral strategies and fixed-length histories | [`BorelCompetition.all_kernels`](Shapley/Cooperation/Histories.lean) |
| Arbitrary behavioral probability kernels | [`BorelCompetition.criterion`, `binary_game`, `scaled_game`](Shapley/Cooperation/Repeated.lean) |
| Finite lotteries | [`Competition.menu`, `binary`, `scaled`](Shapley/Cooperation/Lotteries.lean) |
| Pure and mixed strategies based on the last pair | [`Competition.Recall.boundary` and `pure_boundary`](Shapley/Cooperation/Construction.lean) |

## Reproduce

[lean-toolchain](lean-toolchain) pins Lean 4.35.0. [lake-manifest.json](lake-manifest.json) pins mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies. Use Elan to honor the toolchain. Download the cache once per fresh checkout.

```sh
lake exe cache get
make verify
```

The first run needs network access and enough disk space for mathlib. The [proof checker](scripts/verify.py) compiles the local sources in dependency order to a fresh temporary directory using a single thread and a 1,950 MB Lean limit per file. Warnings cause failure. It checks that every local module is imported and that the reported dependencies of audited theorems are drawn from `propext`, `Classical.choice` and `Quot.sound`. A second Lean process runs the [dependency audit](scripts/Audit.lean). The Python script expands its project import into one `import all` per module so that private declarations and generated lemmas are included. It rejects new axioms and dependencies outside that list. Finally `leanchecker` loads each compiled project module and replays its declarations against that module's imports using the Lean kernel. The script checks the list of replayed modules against the source tree. This uses the same kernel and assumes the pinned dependencies. The temporary directory disappears after the check.

To run the stages separately, use `make proofs` or `make tests`. Without Make, the corresponding commands are

```sh
lake env python3 scripts/verify.py
python3 tests/check_cooperation.py
python3 tests/check_recall.py
python3 tests/check_marginals.py
python3 tests/check_boundaries.py
```

The Python programs use the standard library with assertions enabled. Finite examples can expose transcription mistakes and test the intended interpretation. They do not establish results for unbounded numbers of players. Neither a successful Lean run nor a literature search establishes historical priority.

## Add a paper

1. Use a short stable folder name under `papers/`. Put the article in `paper.tex` with a compiled `paper.pdf`. Explain the mathematical assumptions, theorem names and outstanding checks in a short README.
2. Add its Lean modules under `Shapley/` and import their entry point in `Shapley.lean`. Include a `#print axioms` for each principal result. Keep shared definitions in a separate module when a second paper uses them.
3. Add reproducible examples under `tests/`, include them in the Makefile and update both indexes. Run `make papers` with Tectonic and inspect the rendered pages before committing them. Run `make verify` from a clean checkout when preparing a public version.
