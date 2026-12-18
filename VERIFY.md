# Verification guide

The [root module](Shapley.lean) imports every research module. Run [the checks](#reproduce) to compile the proofs from source, audit dependencies, replay the declarations with Lean's kernel and run the numerical examples.

Lean checks the exact statements in the source files. The tables below connect those statements to the papers. Each paper's README explains the definitions, alternate arguments and extensions. The correspondence with the intended economic model, any claims about the literature and the significance of the results remain questions for readers.

## [Who gets the bonus?](papers/bonus/)

| Result | Lean entry points |
| --- | --- |
| §§1–3 · Input by coalition worths, all four tests, mean and variance of the output measure | [`Games · characterization`](Shapley/Bonus/Games.lean) · [`Observations · mean, variance, sharp`](Shapley/Bonus/Observations.lean) |
| §§1–2 · Matching on arbitrary probability spaces and the unique selector law | [`Selector · representation_iff`](Shapley/Bonus/Selector.lean) · [`Markers · simultaneous`](Shapley/Bonus/Markers.lean) |
| §2 · Integer games and the monotone domain | [`Integer · characterization`](Shapley/Bonus/Integer.lean) · [`Monotone · extension`](Shapley/Bonus/Monotone.lean) |
| §3 · Two proofs that voting forces orders | [`Quotas · good_iff`](Shapley/Bonus/Quotas.lean) · [`Counting · order_of_votes`](Shapley/Bonus/Counting.lean) |
| §3 · Unique order law, uniformity and the Shapley mean | [`Orders · characterization`](Shapley/Bonus/Orders.lean) · [`Shares · marginal_mean`](Shapley/Bonus/Shares.lean) |
| §3 · Individual laws versus joint symmetry, independent choices | [`Tilt · joint_iff`](Shapley/Bonus/Tilt.lean) · [`Independent · counterexample`](Shapley/Bonus/Independent.lean) |
| §4 · Total variation and coupling a finite list of games | [`Variation · variation`](Shapley/Bonus/Variation.lean) · [`Joint · joint`](Shapley/Bonus/Joint.lean) · [`Outliers · unbounded`](Shapley/Bonus/Outliers.lean) |
| §5 · Lower example and dependence on the number of players | [`Lower · sharpness`](Shapley/Bonus/Lower.lean) · [`Rate · growth`](Shapley/Bonus/Rate.lean) |
| §6 · One-unit tests, object ownership and the worked example | [`Units · counterexample`](Shapley/Bonus/Units.lean) · [`Ownership · unbounded`](Shapley/Bonus/Ownership.lean) · [`Three · table`](Shapley/Bonus/Three.lean) |

## [What can random marginal contributions reveal about a game?](papers/identification/)

| Result | Lean entry points |
| --- | --- |
| §2 · Probability of every event, means and variances | [`Moments · statistical`](Shapley/Identification/Moments.lean) · [`Graph · identification`](Shapley/Identification/Graph.lean) |
| §2 · Graph components, counts and reversal-invariant orders | [`Graph · count`](Shapley/Identification/Graph.lean) · [`Reversal · reversal_invariant`](Shapley/Identification/Reversal.lean) |
| §3 · Two-block data, adaptive three-block queries and final signs | [`Two · two_iff`](Shapley/Identification/Two.lean) · [`Adaptive · lower`](Shapley/Identification/Adaptive.lean) · [`Adaptive · upper`](Shapley/Identification/Adaptive.lean) · [`Two · signs_determine`](Shapley/Identification/Two.lean) |
| §3 · Core, superadditivity and the eight games | [`Components · core_unique`](Shapley/Identification/Components.lean) · [`Reversal · superadditive_unique`](Shapley/Identification/Reversal.lean) · [`Four · eight`](Shapley/Identification/Four.lean) · [`Four · core`](Shapley/Identification/Four.lean) |
| §3 · Sharp maximum on arbitrary finite player sets | [`Milner · milner`](Shapley/Identification/Milner.lean) · [`Maximum · maximum`](Shapley/Identification/Maximum.lean) |
| §4 · Hausdorff distance, global orientation and attained error | [`Supports · recovery`](Shapley/Identification/Supports.lean) · [`Hausdorff · hausdorff_recovery`](Shapley/Identification/Hausdorff.lean) · [`Hausdorff · attained`](Shapley/Identification/Hausdorff.lean) |
| §§3–4 · Open dense sets, positive separation and actual orders | [`Hyperplanes · generic`](Shapley/Identification/Hyperplanes.lean) · [`Generic · stable_generic`](Shapley/Identification/Generic.lean) · [`Orders · from_orders`](Shapley/Identification/Orders.lean) |
| Extension · Observing payment amounts exactly with errors in the probabilities | [`Atoms · support_eq`](Shapley/Bonus/Atoms.lean) · [`Decoding · identify`](Shapley/Bonus/Decoding.lean) · [`Middle · hard_pair`](Shapley/Bonus/Middle.lean) · [`Radius · radius`](Shapley/Bonus/Radius.lean) |
| §5 · Common limiting observations without uniform recovery | [`Limit · collision`](Shapley/Identification/Limit.lean) · [`Limit · nonuniform`](Shapley/Identification/Limit.lean) |

## [How much can Shapley uncertainty cancel?](papers/uncertainty/)

| Result | Lean entry points |
| --- | --- |
| §1 · Random orders, predecessor sets and standard deviations | [`Orders · kargin`](Shapley/Uncertainty/Orders.lean) · [`Subsets · kargin`](Shapley/Uncertainty/Subsets.lean) · [`Orders · kargin_2005`](Shapley/Uncertainty/Orders.lean) |
| §1 · Cancellation without normalization | [`Orders · without_normalization`](Shapley/Uncertainty/Orders.lean) |
| §2 · Best coefficient for any finite law, examples and equality | [`Realization · sharp_games`](Shapley/Uncertainty/Realization.lean) · [`Witness · attaining_games`](Shapley/Uncertainty/Witness.lean) · [`OptimalPairs · optimal_pairs`](Shapley/Uncertainty/OptimalPairs.lean) |
| §3 · Construction and parity of the discrete split | [`Balance · integer_balance`](Shapley/Uncertainty/Balance.lean) · [`Shapley · delta_power`](Shapley/Uncertainty/Shapley.lean) |
| §3 · Any player label, attaining games and the table | [`Labels · sharp`](Shapley/Uncertainty/Labels.lean) · [`Witness · witnesses`](Shapley/Uncertainty/Witness.lean) · [`Constants · table`](Shapley/Uncertainty/Constants.lean) |
| §4 · Several games, nonconstant equality and the mass-one case | [`Families · equality_games`](Shapley/Uncertainty/Families.lean) · [`Witness · many`](Shapley/Uncertainty/Witness.lean) |
| §4 · Positive association and the conditioning proof | [`Association · increasing`](Shapley/Uncertainty/Association.lean) · [`Coins · association`](Shapley/Uncertainty/Coins.lean) · [`Integral · beta`](Shapley/Uncertainty/Integral.lean) · [`Conditioning · convex`](Shapley/Uncertainty/Conditioning.lean) |
| §4 · Nonnegative marginals and complete cancellation | [`Quotas · two_players`](Shapley/Uncertainty/Quotas.lean) |

## [Credible punishment and the supplement on recall](papers/cooperation/)

| Result | Lean entry points |
| --- | --- |
| Menu criterion for arbitrary behavioral kernels | [`Histories · all_kernels`](Shapley/Cooperation/Histories.lean) · [`Repeated · criterion`](Shapley/Cooperation/Repeated.lean) |
| Infinite plays, discounted series and cooperation with probability one | [`Streams · step_law`](Shapley/Cooperation/Streams.lean) · [`Accounting · expected_step`](Shapley/Cooperation/Accounting.lean) · [`Returns · return_eq`](Shapley/Cooperation/Returns.lean) · [`Forever · forever_iff`](Shapley/Cooperation/Forever.lean) |
| Direct comparison of expected returns in the paper and supplement | [`Equilibrium · menu, mixed_recall, pure_recall`](Shapley/Cooperation/Equilibrium.lean) |
| Binary actions and observable intensities | [`Repeated · binary_game`](Shapley/Cooperation/Repeated.lean) · [`Repeated · scaled_game`](Shapley/Cooperation/Repeated.lean) |
| Three-state strategy, permanent deviation, endpoints and example | [`Actions · strategy_values`](Shapley/Cooperation/Actions.lean) · [`Actions · permanent`](Shapley/Cooperation/Actions.lean) · [`Actions · endpoint`](Shapley/Cooperation/Actions.lean) · [`Actions · contrast`](Shapley/Cooperation/Actions.lean) |
| Supplement §§1–2 · One continuation game and best responses | [`Recall · reduction`](Shapley/Cooperation/Recall.lean) · [`Necessity · strip`](Shapley/Cooperation/Necessity.lean) |
| Supplement §3 · Mixed and pure threshold constructions | [`Threshold · column_solution`](Shapley/Cooperation/Threshold.lean) · [`Construction · boundary`](Shapley/Cooperation/Construction.lean) |
| Supplement · Binary kernels and whole-strategy deviations | [`Coins · all_strategies`](Shapley/Cooperation/Coins.lean) · [`Transfer · works`](Shapley/Cooperation/Transfer.lean) · [`Stationary · boundary`](Shapley/Cooperation/Stationary.lean) · [`Stationary · pure_boundary`](Shapley/Cooperation/Stationary.lean) |
| Supplement · Numerical values, exact cost, patient players | [`RecallExample · at_boundary`](Shapley/Cooperation/RecallExample.lean) · [`RecallExample · exact_cost`](Shapley/Cooperation/RecallExample.lean) · [`Patience · diverge`](Shapley/Cooperation/Patience.lean) |

## Reproduce

[lean-toolchain](lean-toolchain) pins Lean 4.35.0. [lake-manifest.json](lake-manifest.json) pins mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies. Use Elan to honor the toolchain. Download the cache once per fresh checkout.

```sh
lake exe cache get
make verify
```

The first run needs network access and enough disk space for mathlib. The [proof checker](scripts/verify.py) compiles the local sources in dependency order to a fresh temporary directory using a single thread and a 1,950 MB Lean limit per file. Warnings cause failure. It checks that every local module is imported and that the reported dependencies of audited theorems are drawn from `propext`, `Classical.choice` and `Quot.sound`. A second Lean process runs the [dependency audit](scripts/Audit.lean). The Python script expands its project import into one `import all` per module so that private declarations and generated lemmas are included. It inspects all project declarations, including definitions and instances. It rejects new axioms and dependencies outside that list. A separate count of theorem declarations includes private and compiler-generated lemmas. Finally `leanchecker` loads each compiled project module and replays its declarations against that module's imports using the Lean kernel. The script checks the list of replayed modules against the source tree. This uses the same kernel and assumes the pinned dependencies. The temporary directory disappears after the check.

To run the stages separately, use `make proofs` or `make tests`. Without Make, the corresponding commands are

```sh
lake env python3 scripts/verify.py
python3 tests/check_cooperation.py
python3 tests/check_recall.py
python3 tests/check_marginals.py
python3 tests/check_extensions.py
python3 tests/check_boundaries.py
```

The Python programs use the standard library with assertions enabled. Finite examples can expose transcription mistakes and test the intended interpretation. They do not establish results for unbounded numbers of players. Historical attribution and research priority require a separate review.

## Add a paper

1. Use a short stable folder name under `papers/`. Put the article in `paper.tex` with a compiled `paper.pdf`. Explain the mathematical assumptions, theorem names and outstanding checks in a short README.
2. Add its Lean modules under `Shapley/` and import their entry point in `Shapley.lean`. Include a `#print axioms` for each principal result. Keep shared definitions in a separate module when a second paper uses them.
3. Add reproducible examples under `tests/`, include them in the Makefile and update both indexes. Run `make papers` with Tectonic and inspect the rendered pages before committing them. Run `make verify` from a clean checkout when preparing a public version.
