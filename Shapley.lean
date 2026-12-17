module
public import Shapley.Bonus.Orders
public import Shapley.Cooperation.Lotteries
public import Shapley.Cooperation.Repeated
public import Shapley.Identification.Groups
public import Shapley.Uncertainty.Orders
public import Shapley.Uncertainty.Subsets

/-! Main results. Check the two directions of each characterization. -/
#print axioms Bonus.representation_iff
#print axioms Bonus.good_iff
#print axioms Bonus.orders
#print axioms Bonus.characterization
#print axioms BorelCompetition.criterion
#print axioms BorelCompetition.binary_game
#print axioms BorelCompetition.scaled_game
#print axioms Identification.identification
#print axioms Identification.classification
#print axioms OrderRisk.kargin
#print axioms MarginalRisk.kargin
