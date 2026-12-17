module
public import Shapley.Bonus.Orders
public import Shapley.Cooperation.Lotteries
public import Shapley.Cooperation.Histories
public import Shapley.Identification.Components
public import Shapley.Uncertainty.Realization
public import Shapley.Uncertainty.Subsets

/-! Main results. Check the two directions of each characterization. -/
#print axioms Bonus.representation_iff
#print axioms Bonus.good_iff
#print axioms Bonus.orders
#print axioms Bonus.characterization
#print axioms BorelCompetition.all_kernels
#print axioms BorelCompetition.criterion
#print axioms BorelCompetition.binary_game
#print axioms BorelCompetition.scaled_game
#print axioms Identification.identification
#print axioms Identification.classification
#print axioms Identification.ambiguity
#print axioms Identification.core_unique
#print axioms OrderRisk.kargin
#print axioms OrderRisk.kargin_2005
#print axioms OrderRisk.without_normalization
#print axioms Risk.Law.sharp_games
#print axioms MarginalRisk.kargin
