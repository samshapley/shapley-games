module
public import Shapley.Bonus.Monotone
public import Shapley.Bonus.Parity
public import Shapley.Bonus.Lower
public import Shapley.Cooperation.Histories
public import Shapley.Cooperation.Construction
public import Shapley.Identification.Extremal
public import Shapley.Identification.Queries
public import Shapley.Identification.Supports
public import Shapley.Uncertainty.Families
public import Shapley.Uncertainty.Permutations
public import Shapley.Uncertainty.Subsets

/-! Main results in the order of the papers in the README. -/

#print axioms Bonus.representation_iff
#print axioms Bonus.good_iff
#print axioms Bonus.orders
#print axioms Bonus.characterization
#print axioms Bonus.Restricted.extension
#print axioms Bonus.Restricted.characterization
#print axioms Bonus.Parity.individual
#print axioms Bonus.Parity.witness
#print axioms Bonus.Stability.stability
#print axioms Bonus.Sharpness.sharpness

#print axioms Identification.identification
#print axioms Identification.classification
#print axioms Identification.ambiguity
#print axioms Identification.queries
#print axioms Identification.remaining
#print axioms Identification.core_unique
#print axioms Identification.Extremal.extremal
#print axioms Identification.Cube.recovery
#print axioms Identification.Cube.exact_recovery

#print axioms OrderRisk.kargin
#print axioms OrderRisk.kargin_2005
#print axioms OrderRisk.without_normalization
#print axioms MarginalRisk.kargin
#print axioms Risk.Law.sharp_games
#print axioms Risk.Balance.integer_balance
#print axioms Risk.Balance.delta_power
#print axioms Risk.Balance.sharp_orders
#print axioms Risk.Balance.convex_orders
#print axioms Risk.Law.many_games
#print axioms Risk.Law.equality_games

#print axioms BorelCompetition.criterion
#print axioms BorelCompetition.binary_game
#print axioms BorelCompetition.scaled_game
#print axioms BorelCompetition.all_kernels
#print axioms Competition.Recall.reduction
#print axioms Competition.Recall.strip
#print axioms Competition.Recall.pure_boundary
#print axioms Competition.Recall.boundary
