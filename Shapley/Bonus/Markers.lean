module
public import Shapley.Bonus.Orders
public import Mathlib.Combinatorics.Colex
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Bonus.Binary

/-!
# Binary dividends

A single large integral plan encodes the recipients of all dividends.
Its spacing is chosen for an arbitrary finite set of real target games.
The construction also gives a separating plan inside the integer lattice.
-/

variable {P : Type} [Fintype P] [DecidableEq P]

def weight (v : Plan P) : ℝ := ∑ T, |v T|

omit [DecidableEq P] in
lemma nonneg (v : Plan P) : 0 ≤ weight v :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma bounded (v : Plan P) (σ : Selector P) (i : P) : |award v σ i| ≤ weight v := by
  simp only [award,Finset.sum_apply,Pi.single_apply,weight]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro T _
  split
  · exact le_rfl
  · simp

def labeled (j : Team P → ℕ) (D : ℝ) : Plan P := fun T => D * 2 ^ j T

def assigned (σ : Selector P) (i : P) := univ.filter (fun T => i = (σ T).val)

def digits (j : Team P → ℕ) (σ : Selector P) (i : P) : ℕ :=
  ∑ k ∈ (assigned σ i).image j, 2 ^ k

lemma read (j : Team P → ℕ) (hj : Function.Injective j) (D : ℝ)
    (σ : Selector P) (i : P) : award (labeled j D) σ i = D * (digits j σ i : ℝ) := by
  rw [digits,sum_image hj.injOn,Nat.cast_sum,Finset.mul_sum]
  simp [assigned,sum_filter,award,Finset.sum_apply,Pi.single_apply,labeled]

lemma decode {j : Team P → ℕ} (hj : Function.Injective j)
    {σ τ : Selector P} (he : ∀ i, digits j σ i = digits j τ i) : σ = τ := by
  have eq (i : P) : assigned σ i = assigned τ i :=
    (image_inj hj).mp (Finset.geomSum_injective (n:=2) le_rfl (he i))
  funext T
  have hm : T ∈ assigned σ (σ T).val := by simp [assigned]
  rw [eq] at hm
  exact Subtype.ext (mem_filter.mp hm).2

private lemma spacing {a b D L : ℝ} (m n : ℕ) (pos : 0 < D) (gap : 2 * L < D)
    (ha : |a| ≤ L) (hb : |b| ≤ L)
    (e : D * m + (a - D * n) = b) : m = n := by
  obtain ⟨al,au⟩ := abs_le.mp ha
  obtain ⟨bl,bu⟩ := abs_le.mp hb
  rcases lt_trichotomy m n with h|h|h
  · have q : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [mul_le_mul_of_nonneg_left q pos.le]
  · exact h
  · have q : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [mul_le_mul_of_nonneg_left q pos.le]

/-- The scale from Section 2 suffices with any injective numbering. -/
theorem code {j : Team P → ℕ} (hj : Function.Injective j) {D : ℝ} {v : Plan P}
    (gap : 2 * weight v < D) : Code (labeled j D) v := by
  intro σ τ ρ e
  apply decode hj
  intro i
  rw [award_sub] at e
  have q := congrFun e i
  simp only [Pi.add_apply,Pi.sub_apply,read j hj] at q
  exact spacing _ _ (by linarith [nonneg v]) gap (bounded v τ i) (bounded v ρ i) q

/-- One natural-valued marker works for any finite list of targets. -/
theorem simultaneous (s : Finset (Plan P)) :
    ∃ z : Plan P, (∀ T, ∃ n : ℕ, (n:ℝ) = z T) ∧ ∀ v ∈ s, Code z v := by
  obtain ⟨N,hN⟩ := exists_nat_gt (∑ v ∈ s, 2 * weight v)
  let j : Team P → ℕ := fun T => (Fintype.equivFin (Team P) T).val
  have inj : Function.Injective j :=
    fun _ _ e => (Fintype.equivFin (Team P)).injective (Fin.ext e)
  refine ⟨labeled j N,fun T => ⟨N * 2 ^ j T,?_⟩,fun v hv => code inj ?_⟩
  · simp [labeled]
  · exact lt_of_le_of_lt (single_le_sum (f:=fun a => 2 * weight a)
      (fun w _ => mul_nonneg (by norm_num) (nonneg w)) hv) hN

#print axioms code
#print axioms simultaneous
end Bonus.Binary
