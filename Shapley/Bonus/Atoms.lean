module
public import Shapley.Bonus.Observations
public import Shapley.Identification.Orders
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
open Finset MeasureTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace Bonus.Games

/-!
# Each possible payment has a minimum probability

For a given player, every incoming edge has a probability determined
only by the number of predecessors. Several edges may give the same
payment. One middle-level edge has the smallest possible probability.
-/

open Risk.Balance (Draw atom predSet image_some pred_probability)
open OrderRisk.Labels (Others population)

variable {P : Type} [Fintype P] [DecidableEq P]

def canonical (P : Type) [Fintype P] [DecidableEq P] : Lottery P where
  law := uniformLaw
  prob v := ⟨by simpa [uniformLaw,mix_apply] using uniform_total P⟩

lemma canonical_tests : Tests (canonical P) := (characterization _).mpr fun _ => rfl

/-- A format that also makes sense for an observed frequency table. -/
abbrev Table (P : Type) := P → ℝ → ℝ

def frequencies (μ : Measure (Pay P)) : Table P :=
  fun i z => μ.real {x | x i = z}

def observed (v : Game P) := frequencies (uniformLaw v)

omit [Fintype P] [DecidableEq P] in
lemma event (i : P) (z : ℝ) : MeasurableSet {x : Pay P | x i = z} :=
  measurableSet_eq_fun (measurable_pi_apply i) measurable_const

lemma formula (v : Game P) (i : P) (z : ℝ) :
    observed v i z = 𝔼 π : Order P, if OrderRisk.marginal v.val i π = z then (1:ℝ) else 0 := by
  change ((canonical P).law v).real {x | x i = z} = _
  rw [←integral_indicator_one (event i z),integrate canonical_tests]
  apply Finset.expect_congr rfl
  intro π _
  by_cases e : OrderRisk.marginal v.val i π = z <;> simp [Set.indicator,vector,e]

def least (n : ℕ) : ℝ :=
  1 / (((n-1:ℕ):ℝ) + 1) / (n-1).choose ((n-1)/2)

lemma least_pos (n : ℕ) : 0 < least n := by
  have c : 0 < ((n-1).choose ((n-1)/2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : (n-1)/2 ≤ n-1)
  unfold least
  positivity

lemma least_le (i : P) (A : Finset (Others i)) :
    least (Fintype.card P) ≤ 𝔼 π, atom A π := by
  have n : Fintype.card P - 1 = Fintype.card (Others i) := by have := population i; omega
  rw [least,n,pred_probability,div_div]
  apply one_div_le_one_div_of_le
  · have a := Nat.choose_pos (card_le_univ A)
    positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Nat.choose_le_middle A.card (Fintype.card (Others i))

lemma marginal_on {Q : Type} [Fintype Q] [DecidableEq Q] (u : OrderRisk.Game (Option Q))
    {π τ : Draw Q} (e : predSet π = predSet τ) :
    OrderRisk.marginal u none π = OrderRisk.marginal u none τ := by
  simp only [OrderRisk.marginal,←image_some,e]

lemma weight (v : Game P) (i : P) (π : Order P) :
    least (Fintype.card P) ≤ observed v i (OrderRisk.marginal v.val i π) := by
  let e := Equiv.optionSubtypeNe i
  obtain ⟨τ,rfl⟩ := (OrderRisk.Labels.orders e).surjective π
  apply (least_le i (predSet τ)).trans
  rw [formula,←Fintype.expect_equiv (OrderRisk.Labels.orders e) (fun ρ =>
      if OrderRisk.marginal v.val i (OrderRisk.Labels.orders e ρ) = OrderRisk.marginal v.val i (OrderRisk.Labels.orders e τ)
      then (1:ℝ) else 0) _ (fun _ => rfl)]
  apply Finset.expect_le_expect
  intro ρ _
  unfold atom
  split
  · rename_i eq
    have a := marginal_on (OrderRisk.Labels.pull e v.val) eq
    rw [OrderRisk.Labels.marginal_eq,OrderRisk.Labels.marginal_eq] at a
    change OrderRisk.marginal v.val i (OrderRisk.Labels.orders e ρ) = OrderRisk.marginal v.val i (OrderRisk.Labels.orders e τ) at a
    simp [a]
  split <;> norm_num

def possible (v : Game P) (i : P) := Identification.Cube.support v.val i

theorem dichotomy (v : Game P) (i : P) (z : ℝ) :
    (z ∈ possible v i ∧ least (Fintype.card P) ≤ observed v i z) ∨
    (z ∉ possible v i ∧ observed v i z = 0) := by
  by_cases h : z ∈ possible v i
  · refine Or.inl ⟨h,?_⟩
    rw [possible,Identification.Cube.range] at h
    obtain ⟨π,rfl⟩ := h
    exact weight v i π
  refine Or.inr ⟨h,?_⟩
  rw [possible,Identification.Cube.range] at h
  have a (π : Order P) : OrderRisk.marginal v.val i π ≠ z := fun e => h ⟨π,e⟩
  simp [formula,a]

theorem support_eq {F : Lottery P} (h : Tests F) (v : Game P) (i : P) :
    {z | 0 < frequencies (F.law v) i z} = Identification.Cube.support v.val i := by
  rw [h.law]
  ext z
  change 0 < observed v i z ↔ z ∈ possible v i
  rcases dichotomy v i z with ⟨a,b⟩|⟨a,b⟩
  · exact iff_of_true (lt_of_lt_of_le (least_pos _) b) a
  rw [b]
  exact iff_of_false (lt_irrefl _) a

#print axioms weight
#print axioms support_eq
end Bonus.Games
