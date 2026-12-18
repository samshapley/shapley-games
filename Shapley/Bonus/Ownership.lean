module
public import Shapley.Bonus.Shares
public import Shapley.Identification.Components
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section
open Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section
namespace Bonus.Ownership

/-!
# Objects with possibly overlapping teams of owners

Each individual object has a nonempty set of owners. A selector sends
all the objects with the same owner set to a single member. This gives
a core allocation for any selector, and equal shares in expectation
under the uniform order. We also prove the obstruction from intact
batches using only the matching at zero.
-/

variable {P I : Type} [Fintype P] [DecidableEq P] [Fintype I]

def inventory (owners : I → Team P) : Plan P :=
  ∑ a, Pi.single (owners a) 1

omit [Fintype P] in
lemma multiplicity (owners : I → Team P) (T : Team P) :
    inventory owners T = ((univ.filter fun a => owners a = T).card : ℝ) := by
  rw [inventory,Finset.sum_apply]
  simp [Pi.single_apply,eq_comm]

lemma owned (owners : I → Team P) (S : Finset P) :
    worth (inventory owners) S = ((univ.filter fun a => (owners a).val ⊆ S).card : ℝ) := by
  rw [inventory,worth_sum]
  simp [worth_single]

lemma assigned (owners : I → Team P) (σ : Selector P) (i : P) :
    award (inventory owners) σ i =
      ((univ.filter fun a => (σ (owners a)).val = i).card : ℝ) := by
  rw [inventory,award_sum]
  simp [award_single,Pi.single_apply,eq_comm]

/-- The whole coalition receives at least the number of objects it owns outright. -/
theorem guarantee (owners : I → Team P) (σ : Selector P) (S : Finset P) :
    worth (inventory owners) S ≤ ∑ i ∈ S, award (inventory owners) σ i := by
  simp only [inventory,worth_sum,worth_single,award_sum,award_single,Pi.single_apply]
  rw [sum_comm (s:=S)]
  apply sum_le_sum
  intro a _
  rw [sum_ite_eq']
  by_cases sub : (owners a).val ⊆ S
  · simp [sub,sub (σ (owners a)).property]
  · simp only [ite_eq_right sub]
    split <;> norm_num

def game (owners : I → Team P) : Identification.Game P :=
  fun S => worth (inventory owners) S.toFinset

theorem core (owners : I → Team P) : Identification.HasCore (game owners) := by
  obtain ⟨σ⟩ : Nonempty (Selector P) := inferInstance
  refine ⟨award (inventory owners) σ,?_,?_⟩
  · simpa only [game,Set.toFinset_univ] using efficient (inventory owners) σ
  · intro A
    rw [←sum_filter]
    have eq : univ.filter (fun i => i ∈ A) = A.toFinset := by ext; simp
    rw [eq]
    exact guarantee owners σ _

/-- Combining the core guarantee with grouped identification recovers
all owner-set multiplicities, even for two different lists of objects. -/
theorem counts {J : Type} [Fintype J] [Nonempty P]
    (a : I → Team P) (b : J → Team P) (h : Identification.SameLaw (game a) (game b)) :
    ∀ T, (univ.filter fun i => a i = T).card = (univ.filter fun j => b j = T).card := by
  have e := Identification.core_unique (v:=game a) (w:=game b)
    (by simp [game,worth_zero]) (by simp [game,worth_zero]) h (core a) (core b)
  have inv : inventory a = inventory b := by
    apply worth_inj
    funext S
    simpa [game] using congrFun e (↑S : Set P)
  intro T
  have v := congrFun inv T
  rw [multiplicity,multiplicity] at v
  exact_mod_cast v

theorem equal_shares (owners : I → Team P) (i : P) :
    (𝔼 π : Order P, marginal (inventory owners) π i) =
      ∑ a, if i ∈ (owners a).val then (1:ℝ) / (owners a).val.card else 0 := by
  let : Nonempty (Order P) := ⟨Fintype.equivFin P⟩
  simp only [marginal_eq,inventory,award_sum,award_single,Pi.single_apply,expect_sum_comm]
  exact sum_congr rfl fun a _ => Shares.equal_share Shares.orders (owners a) 1 i

/-- Zero and the intact matching for this one batch are sufficient. -/
theorem intact {F : Rule P} (z : StartsZero F) (T : Team P) (k : ℕ)
    (m : Match (F.law 0) (F.law (Pi.single T (k:ℝ)))
      (fun x y => ∃ i : ↥T.val, y = x + Pi.single i.val (k:ℝ))) :
    ∀ᵐ x ∂F.law (Pi.single T (k:ℝ)), ∃ i : ↥T.val, x = Pi.single i.val (k:ℝ) := by
  let S := Set.range (fun i : ↥T.val => (Pi.single i.val (k:ℝ) : Pay P))
  have finite : S.Finite := Set.finite_range _
  have e := m.bound (Set.finite_singleton 0) finite (by
    rintro x y ⟨i,rfl⟩ hx
    rw [Set.mem_singleton_iff.mp hx,zero_add]
    exact ⟨i,rfl⟩)
  rw [show F.law 0 = Measure.dirac 0 from z,Measure.dirac_apply_of_mem (by simp)] at e
  have whole : ∀ᵐ x ∂F.law (Pi.single T (k:ℝ)), x ∈ S := by
    apply ae_iff.mpr
    change F.law (Pi.single T (k:ℝ)) Sᶜ = 0
    rw [prob_compl_eq_one_sub finite.measurableSet]
    exact tsub_eq_zero_of_le e
  filter_upwards [whole] with x hx
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,hi.symm⟩

theorem unbounded {F : Rule P} (z : StartsZero F) (T : Team P) (size : 2 ≤ T.val.card)
    (m : ∀ k : ℕ, 0 < k → Match (F.law 0) (F.law (Pi.single T (k:ℝ)))
      (fun x y => ∃ i : ↥T.val, y = x + Pi.single i.val (k:ℝ))) (B : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∀ᵐ x ∂F.law (Pi.single T (k:ℝ)),
      ∃ i ∈ T.val, B < |x i - (k:ℝ) / T.val.card| := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (2*B))
  have kp : 0 < (k:ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have kh : 2 * B < k := lt_of_le_of_lt (le_max_right _ _) hk
  have pos : 0 < k := by exact_mod_cast kp
  have sz : (2:ℝ) ≤ T.val.card := by exact_mod_cast size
  have half : (k:ℝ) / T.val.card ≤ (k:ℝ)/2 :=
    div_le_div_of_nonneg_left kp.le (by norm_num) sz
  refine ⟨k,pos,?_⟩
  filter_upwards [intact z T k (m _ pos)] with x hx
  obtain ⟨i,rfl⟩ := hx
  refine ⟨i.val,i.property,?_⟩
  rw [Pi.single_eq_same]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

#print axioms guarantee
#print axioms counts
#print axioms equal_shares
#print axioms unbounded
end Bonus.Ownership
