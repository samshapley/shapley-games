module
public import Shapley.Bonus.Endpoints
public import Shapley.Bonus.Grid
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section
open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace Bonus.Units
open Endpoints Bonus.Lattice

/-!
# Testing a single unit does not suffice

This construction works for every player count at least two and every
integer game, including negative dividends. It even respects relabeling
on the full real domain. The failure for a large bonus rules out *any*
matching, including matchings outside the given finite implementation.
-/

variable {P : Type} [Fintype P] [DecidableEq P]
variable (h : 2 ≤ Fintype.card P) (K : ℕ)

/-- Only the integer one-unit test. -/
def UnitTest (F : Rule P) : Prop :=
  ∀ v, Grid v → ∀ T : Team P, Match (F.law v) (F.law (v+Pi.single T 1))
    (fun x y => ∃ i : ↥T.val, y = x + Pi.single i.val 1)

def Cutoff : Prop := 0 < K ∧ pairs (grand h) ≤ K ∧ ∀ k : Rank P, quota k (grand h) ≤ K

include h in
lemma choose_cutoff : ∃ K, Cutoff h K := by
  let A := ∑ k : Rank P, |quota k (grand h)|
  have pos : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨n,hn⟩ := exists_nat_gt (|pairs (grand h)| + A)
  refine ⟨n,?_,?_,?_⟩
  · have q : 0 < (n : ℝ) := lt_of_le_of_lt (add_nonneg (abs_nonneg _) pos) hn
    exact_mod_cast q
  · exact (le_abs_self _).trans ((le_add_of_nonneg_right pos).trans hn.le)
  · intro k
    have q : |quota k (grand h)| ≤ A :=
      single_le_sum (f:=fun k => |quota k (grand h)|) (fun _ _ => abs_nonneg _) (mem_univ k)
    exact (le_abs_self _).trans (q.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hn.le))

def extra (v : Plan P) : ℝ := max (v (grand h) - K) 0

def pay (v : Plan P) (π : Order P) := award v (last π) + move h π (extra h K v)

def rule : Rule P where
  law v := mix (fun _ => uniform P) (pay h K v)
  prob _ := ⟨by simpa [mix_apply] using uniform_total P⟩

lemma unchanged (v : Plan P) (hv : v (grand h) ≤ K) :
    (rule h K).law v = (randomOrder P).law v := by
  have e : pay h K v = marginal v := by
    funext π
    simp only [pay,extra,max_eq_right (sub_nonpos.mpr hv),move_zero,add_zero,marginal_eq]
  exact congrArg (mix fun _ => uniform P) e

theorem equivariant : Label.Equivariant (rule h K) := by
  intro e v E
  have eq (π : Order P) :
      pay h K (Label.plan e v) (Label.order e π) = pay h K v π ∘ e.symm := by
    have a : extra h K (Label.plan e v) = extra h K v := by
      have t := Label.plan_apply e v (grand h)
      rw [labels] at t
      rw [extra,extra,t]
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [pay,Pi.add_apply,Label.last_equivariant,Label.award_at,a,move_at,
      Function.comp_apply,e.symm_apply_apply]
  simp only [rule,mix_apply]
  symm
  refine Fintype.sum_equiv (Label.order e) _ _ ?_
  intro π
  simp only [eq,Set.mem_preimage]

omit [Fintype P] [DecidableEq P] in
lemma next {x : ℝ} (ix : Whole x) (hx : x < K) : x + 1 ≤ K := by
  obtain ⟨z,rfl⟩ := ix
  have h' : z < (K:ℤ) := by exact_mod_cast hx
  exact_mod_cast Int.add_one_le_of_lt h'

lemma advance {v : Plan P} (iv : Grid v) (T : Team P) (π : Order P) :
    ∃ i : ↥T.val, pay h K (v+Pi.single T 1) π = pay h K v π + Pi.single i.val 1 := by
  by_cases active : T = grand h ∧ (K:ℝ) ≤ v (grand h)
  · obtain ⟨rfl,cut⟩ := active
    have e : extra h K (v + Pi.single (grand h) 1) = extra h K v + 1 := by
      rw [extra,extra,Pi.add_apply,Pi.single_eq_same,max_eq_left (by linarith),
        max_eq_left (by linarith)]
      ring
    refine ⟨⟨first h π,mem_univ _⟩,?_⟩
    rw [pay,pay,award_add,award_single,e,move_add]
    unfold move finalPlayer
    abel
  · have e : extra h K (v + Pi.single T 1) = extra h K v := by
      by_cases t : T = grand h
      · have lt := lt_of_not_ge fun q => active ⟨t,q⟩
        rw [t,extra,extra,Pi.add_apply,Pi.single_eq_same,
          max_eq_right (sub_nonpos.mpr (next K (iv _) lt)),
          max_eq_right (sub_nonpos.mpr lt.le)]
      · simp [extra,Pi.single_eq_of_ne (Ne.symm t)]
    refine ⟨last π T,?_⟩
    simp only [pay,award_add,award_single,e]
    abel

theorem unit : UnitTest (rule h K) := by
  intro v iv T
  exact match_mix (fun _ => uniform P) (pay h K v) (pay h K (v+Pi.single T 1))
    (fun x y => ∃ i : ↥T.val, y = x + Pi.single i.val 1) (advance h K iv T)

lemma starts : StartsZero (rule h K) := by
  unfold StartsZero
  rw [unchanged h K 0 (by simp)]
  exact ((Bonus.characterization _).mpr rfl).1

lemma votes (good : Cutoff h K) : Voting (rule h K) := by
  intro k
  rw [unchanged _ _ _ (good.2.2 k)]
  exact ((Bonus.characterization (randomOrder P)).mpr rfl).2.2.1 k

def batch : Plan P := Pi.single (grand h) ((K:ℝ)+1)

lemma two_payments (π : Order P) :
    pay h K (batch h K) π =
      Pi.single (finalPlayer h π) (K:ℝ) + Pi.single (first h π) 1 := by
  have ex : extra h K (batch h K) = 1 := by
    simp [extra,batch]
  rw [pay,ex,batch,award_single,Pi.single_add]
  unfold move finalPlayer
  abel

lemma away (hk : 0 < K) (π : Order P) :
    pay h K (batch h K) π ∉ Set.range (fun i : P => (Pi.single i ((K:ℝ)+1) : Pay P)) := by
  rintro ⟨i,e⟩
  have q := congrFun e (first h π)
  have pos : 0 < (K:ℝ) := by exact_mod_cast hk
  dsimp only at q
  rw [two_payments,Pi.add_apply,Pi.single_eq_of_ne (distinct h π),Pi.single_eq_same,
    zero_add,Pi.single_apply] at q
  split at q <;> linarith

theorem no_batch (hk : 0 < K) :
    ¬ Match ((rule h K).law 0) ((rule h K).law (batch h K))
      (fun x y => ∃ i : ↥(grand h).val, y = x + Pi.single i.val ((K:ℝ)+1)) := by
  intro m
  let S := Set.range (fun i : P => (Pi.single i ((K:ℝ)+1) : Pay P))
  have a : (rule h K).law (batch h K) S = 0 := by
    simp only [rule,mix_apply]
    exact sum_eq_zero fun π _ => ite_eq_right (away h K hk π)
  have q := m.bound (Set.finite_singleton 0) (Set.finite_range _ : S.Finite) (by
    rintro x y ⟨i,rfl⟩ hx
    rw [Set.mem_singleton_iff.mp hx,zero_add]
    exact ⟨i.val,rfl⟩)
  rw [a,show (rule h K).law 0 = Measure.dirac 0 from starts h K,
    Measure.dirac_apply_of_mem (by simp)] at q
  exact (by norm_num : ¬ (1:ℝ≥0∞) ≤ 0) q

include h in
theorem counterexample :
    ∃ F : Rule P, StartsZero F ∧ UnitTest F ∧ Voting F ∧ Symmetric F ∧
      Label.Equivariant F ∧ ¬ Lattice.Tests F := by
  obtain ⟨k,good⟩ := choose_cutoff h
  have e := equivariant h k
  refine ⟨rule h k,starts h k,unit h k,votes h k good,e.symmetric,e,?_⟩
  intro t
  have i : Whole ((k:ℝ)+1) := ⟨(k:ℤ)+1,by simp⟩
  have q := t 0 empty (grand h) _ i (by positivity)
  rw [zero_add] at q
  exact no_batch h k good.1 q

#print axioms counterexample
#print axioms two_payments
#print axioms no_batch
end Bonus.Units
