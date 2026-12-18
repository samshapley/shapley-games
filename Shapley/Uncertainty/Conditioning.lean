module
public import Shapley.Uncertainty.Permutations
public import Shapley.Uncertainty.Coins
public import Shapley.Uncertainty.Integral

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Risk.Arrival
open Balance

/-!
# The conditioning proof for supermodular games

We integrate each atom separately, so the mixture identity covers every
real-valued payoff function and needs no conditional probability at a
single time of measure zero. Combining the two covariance inequalities
gives a second proof of the convex bound, independent of FKG.
-/

variable {P : Type} [Fintype P] [DecidableEq P] (hp : 0 < Fintype.card P)

theorem atom_mass (A : Finset P) :
    I (atom A.card (Fintype.card P-A.card)) = (measure P hp).p A := by
  rw [beta,mass_fac,Nat.add_sub_of_le (card_le_univ A),Nat.factorial_succ,factor]
  push_cast
  rfl

theorem mixture (f : Finset P → ℝ) : I (Coins.mean univ f) = (measure P hp).E f := by
  unfold I Coins.mean
  rw [powerset_univ,card_univ]
  let g := fun A : Finset P => fun t => atom A.card (Fintype.card P-A.card) t * f A
  have c (A : Finset P) : Continuous (g A) := (cont _ _).mul continuous_const
  change (∫ t : ℝ in (0:ℝ)..1, ∑ A : Finset P, g A t) = _
  rw [intervalIntegral.integral_finsetSum (f:=g) (fun A _ => (c A).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro A _
  unfold g
  rw [intervalIntegral.integral_mul_const]
  exact congrArg (fun z => z * f A) (atom_mass hp A)

include hp in
theorem identity (f : Finset P → ℝ) :
    (𝔼 π : Draw P, f (predSet π)) = I (Coins.mean univ f) := by
  rw [expectation hp,mixture hp]

theorem covariance {f g : Finset P → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (measure P hp).E f * (measure P hp).E g ≤ (measure P hp).E (fun A => f A * g A) := by
  rw [←mixture hp,←mixture hp,←mixture hp]
  have a := Coins.continuous univ f
  have b := Coins.continuous univ g
  exact (comonotone a b (Coins.increasing _ hf) (Coins.increasing _ hg)).trans
    (mono (a.mul b) (Coins.continuous _ _) (fun _ t => Coins.association _ hf hg t))

include hp in
theorem convex {v w : Game P} (hv : ConvexGame v) (hw : ConvexGame w) :
    OrderRisk.uncertainty v none + OrderRisk.uncertainty w none ≤
      OrderRisk.uncertainty (v+w) none := by
  rw [variance hp,variance hp,variance hp,Law.D_add,Law.Vadd]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (covariance hp (monotone_D hv) (monotone_D hw))))

#print axioms atom_mass
#print axioms identity
#print axioms covariance
#print axioms convex
end Risk.Arrival
