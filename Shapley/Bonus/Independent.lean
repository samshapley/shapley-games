module
public import Shapley.Bonus.Shares
public import Shapley.Bonus.Endpoints
public import Shapley.Bonus.Geometry
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
open Finset MeasureTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace Bonus.Independent

/-!
# Independent choices satisfy every test except voting

Draw uniformly from the Cartesian product of the teams. Factorization
of every product of real test functions proves independence and identifies
each factor as uniform. The separate mean formula uses only invariance.
-/

variable {P : Type} [Fintype P]

theorem factorization (f : ∀ T : Team P, ↥T.val → ℝ) :
    (𝔼 σ : Selector P, ∏ T : Team P, f T (σ T)) =
      ∏ T : Team P, 𝔼 i : ↥T.val, f T i := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib,Fintype.prod_sum]
  unfold Selector
  rw [Fintype.card_pi,Nat.cast_prod]

def mass (P : Type) [Fintype P] : ℝ≥0∞ := (Fintype.card (Selector P) : ℝ≥0∞)⁻¹

lemma total (P : Type) [Fintype P] : (∑ _ : Selector P, mass P) = 1 := by
  rw [sum_const,card_univ,nsmul_eq_mul,mass]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

variable [DecidableEq P]

def lottery (P : Type) [Fintype P] [DecidableEq P] : Rule P where
  law v := mix (fun _ => mass P) (award v)
  prob _ := ⟨by simpa [mix_apply] using total P⟩

lemma representation (P : Type) [Fintype P] [DecidableEq P] :
    Represents (lottery P) (fun _ => mass P) := fun _ _ => mix_apply _ _ _

theorem equivariant (P : Type) [Fintype P] [DecidableEq P] :
    Label.Equivariant (lottery P) := by
  intro e v E
  rw [representation,representation]
  symm
  refine Fintype.sum_equiv (Label.choices e) _ _ ?_
  intro σ
  simp only [Label.award_eq,Set.mem_preimage]

open Endpoints

lemma minus_two (h : Fintype.card P = 3) (π : Order P) :
    ∃ (k : Rank P) (σ : Selector P) (i : P), award (quota k) σ i = -2 := by
  have hn : 2 ≤ Fintype.card P := by omega
  let k : Rank P := ⟨1,by omega⟩
  have coef : quota k (grand hn) = -2 := by
    have e := Sharpness.signed_coefficient k (grand hn)
    norm_num [k,show (grand hn).val.card = 3 by simp [grand,h],Nat.choose] at e
    exact e
  refine ⟨k,reroute hn π,first hn π,?_⟩
  have ne : π (first hn π) ≠ k := by
    intro eq
    have t := first_zero hn π
    rw [eq] at t
    exact Nat.one_ne_zero t
  rw [adjusted,Pi.add_apply,vote_last,ite_eq_right ne,coef]
  simp [move,distinct hn π]

/-- In a three-player game a payment of minus two has positive probability. -/
theorem negative (h : Fintype.card P = 3) :
    ∃ (k : Rank P) (i : P), 0 < (lottery P).law (quota k) {x | x i = -2} := by
  obtain ⟨k,σ,i,e⟩ := minus_two h (Fintype.equivFin P)
  refine ⟨k,i,?_⟩
  rw [representation]
  refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ σ))
  rw [ite_eq_left (show award (quota k) σ ∈ {x : Pay P | x i = -2} from e)]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

theorem counterexample (h : Fintype.card P = 3) :
    StartsZero (lottery P) ∧ Local (lottery P) ∧ Symmetric (lottery P) ∧
    (∀ (v : Plan P) (i : P), (𝔼 σ : Selector P, award v σ i) =
      𝔼 π : Order P, marginal v π i) ∧ ¬ Voting (lottery P) := by
  obtain ⟨l,z⟩ := (representation P).local_zero
  refine ⟨z,l,(equivariant P).symmetric,Shares.selector_mean,?_⟩
  intro vote
  obtain ⟨k,i,pos⟩ := negative h
  have sub : {x : Pay P | x i = -2} ⊆ {x : Pay P | ¬ ∀ j, 0 ≤ x j} := by
    intro x hx h'
    have q := h' i
    rw [show x i = -2 from hx] at q
    norm_num at q
  exact pos.not_ge ((measure_mono sub).trans_eq (ae_iff.mp (vote k)))

#print axioms factorization
#print axioms negative
#print axioms counterexample
end Bonus.Independent
