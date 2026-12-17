module
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
/-!
# The variance bound for two superadditive games

We sample the same uniformly random order for both games. An order is a
bijection from players to ranks. All expectations here are finite averages.
-/
noncomputable section
open Finset
open scoped BigOperators
namespace OrderRisk

section Variance
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

def variance (X : Ω → ℝ) : ℝ := 𝔼 w, (X w - 𝔼 u, X u)^2

lemma moments (X : Ω → ℝ) :
    variance X = (𝔼 w, X w ^ 2) - (𝔼 w, X w)^2 := by
  unfold variance
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul,
    ← mul_expect, Fintype.expect_const]
  ring

lemma translate (X : Ω → ℝ) (c : ℝ) :
    variance (fun w => X w - c) = variance X := by
  simp only [variance, expect_sub_distrib, Fintype.expect_const, sub_sub_sub_cancel_right]

/-- For nonnegative variables sharing a zero event of probability p. -/
lemma common_zero (X Y Z : Ω → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (hX : ∀ w, 0 ≤ X w) (hY : ∀ w, 0 ≤ Y w)
    (hZ : ∀ w, Z w * (X w + Y w) = X w + Y w)
    (hP : (𝔼 w, (Z w)^2) = 1-p) :
    2*p/(1+p) * (variance X + variance Y) ≤ variance (fun w => X w + Y w) := by
  have h := expect_mul_sq_le_sq_mul_sq univ Z (fun w => X w + Y w)
  simp only [hZ,hP] at h
  have hfg : 0 ≤ 𝔼 w, X w * Y w := expect_nonneg fun w _ => mul_nonneg (hX w) (hY w)
  have eq : (1+p)*variance (fun w => X w + Y w) - 2*p*(variance X+variance Y) =
      (1-p)*(𝔼 w, (X w + Y w)^2) - (𝔼 w, (X w + Y w))^2 +
      p*((𝔼 w, X w) - (𝔼 w, Y w))^2 + 4*p*(𝔼 w, X w*Y w) := by
    have expand (w : Ω) : (X w + Y w)^2 = X w^2 + Y w^2 + 2*(X w*Y w) := by ring
    simp only [moments, expand, expect_add_distrib, ← mul_expect]
    ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (1+p)]
  exact sub_nonneg.mp (eq.symm ▸ (show 0 ≤ (1-p)*(𝔼 w, (X w + Y w)^2) -
      (𝔼 w, (X w + Y w))^2 + p*((𝔼 w, X w) - (𝔼 w, Y w))^2 +
      4*p*(𝔼 w, X w*Y w) from add_nonneg
        (add_nonneg (sub_nonneg.mpr h) (mul_nonneg hp (sq_nonneg _)))
        (mul_nonneg (by positivity) hfg)))
end Variance

variable {P : Type} [Fintype P] [DecidableEq P]
abbrev Order (P : Type) [Fintype P] := P ≃ Fin (Fintype.card P)
instance : Nonempty (Order P) := ⟨Fintype.equivFin P⟩

def first (i : P) (π : Order P) : ℝ := if (π i).val = 0 then 1 else 0

lemma first_sum [Nonempty P] (π : Order P) : (∑ i, first i π) = 1 := by
  have hn : 0 < Fintype.card P := by exact Fintype.card_pos
  let z : Fin (Fintype.card P) := ⟨0,hn⟩
  have eq (i : P) : (π i).val = 0 ↔ i = π.symm z := by
    rw [Equiv.eq_symm_apply]
    exact ⟨fun e => Fin.ext e,fun h => by rw [h]⟩
  simp [first,eq]

lemma first_mean (i : P) : (𝔼 π, first i π) = 1/(Fintype.card P : ℝ) := by
  have hn : 0 < (Fintype.card P : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  let : Nonempty P := ⟨i⟩
  have eq (j : P) : (𝔼 π, first j π) = (𝔼 π, first i π) := by
    apply Fintype.expect_equiv ((Equiv.swap i j).equivCongr (Equiv.refl _))
    intro π
    simp [first]
  apply (eq_div_iff hn.ne').mpr
  rw [mul_comm]
  calc
    _ = ∑ j : P, 𝔼 π, first j π := by simp only [eq, sum_const, card_univ, nsmul_eq_mul]
    _ = 𝔼 π, ∑ j, first j π := (expect_sum_comm _ _ (fun π j => first j π)).symm
    _ = 1 := by simp only [first_sum, Fintype.expect_const]

abbrev Game (P : Type) := Finset P → ℝ

def superadditive (v : Game P) : Prop :=
  v ∅ = 0 ∧ ∀ A B, Disjoint A B → v A + v B ≤ v (A ∪ B)

def before (i : P) (π : Order P) := univ.filter (fun j => π j < π i)
def marginal (v : Game P) (i : P) (π : Order P) := v (insert i (before i π)) - v (before i π)
def uncertainty (v : Game P) (i : P) := variance (marginal v i)

lemma baseline {v : Game P} (hv : superadditive v) (i : P) (π : Order P) :
    0 ≤ marginal v i π - v {i} := by
  have e := hv.2 {i} (before i π) (disjoint_singleton_left.mpr (by simp [before]))
  rw [singleton_union] at e
  unfold marginal
  linarith

lemma arrives_first {v : Game P} (hv : superadditive v) (i : P) (π : Order P)
    (h : (π i).val = 0) : marginal v i π = v {i} := by
  have e : before i π = ∅ := by
    ext j
    simp [before,Fin.lt_def,h]
  simp [marginal,e,hv.1]

/-- The variance version of Kargin (2003), Conjecture 4.1. -/
theorem kargin (i : P) {v w : Game P} (hv : superadditive v) (hw : superadditive w) :
    2 / ((Fintype.card P : ℝ)+1) * (uncertainty v i + uncertainty w i) ≤
      uncertainty (fun S => v S + w S) i := by
  let n : ℝ := Fintype.card P
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  let Z := fun π => 1 - first i π
  have hP : (𝔼 π, (Z π)^2) = 1 - 1/n := by
    have e (π) : (Z π)^2 = 1 - first i π := by
      unfold Z first
      split <;> norm_num
    simp only [e,expect_sub_distrib,Fintype.expect_const,first_mean,n]
  have h := common_zero (fun π => marginal v i π - v {i}) (fun π => marginal w i π - w {i})
    Z (1/n) (by positivity) (baseline hv i) (baseline hw i) (by
      intro π
      by_cases e : (π i).val = 0
      · simp [arrives_first hv i π e,arrives_first hw i π e]
      · simp [Z,first,e]) hP
  have hc : 2*(1/n)/(1+1/n) = 2/(n+1) := by field_simp
  have he : (fun π => marginal v i π - v {i} + (marginal w i π - w {i})) =
      fun π => marginal (fun S => v S + w S) i π - (v {i}+w {i}) := by
    funext π
    unfold marginal
    ring
  rw [hc,translate,translate,he,translate] at h
  exact h

/-- Kargin (2005), eq. (4), uses standard deviation. -/
def deviation (v : Game P) (i : P) := Real.sqrt (uncertainty v i)

lemma deviation_sq (v : Game P) (i : P) : (deviation v i)^2 = uncertainty v i :=
  Real.sq_sqrt (expect_nonneg (fun _ _ => sq_nonneg _))

/-- Conjecture 1, equation (27), in the author's journal proof. -/
theorem kargin_2005 (i : P) {v w : Game P} (hv : superadditive v) (hw : superadditive w) :
    Real.sqrt (2 / ((Fintype.card P : ℝ)+1)) *
      Real.sqrt (deviation v i ^ 2 + deviation w i ^ 2) ≤
        deviation (fun S => v S + w S) i := by
  rw [deviation_sq,deviation_sq,← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (kargin i hv hw)


/-- The bare disjoint-coalition inequality does not force v(∅) = 0. -/
def bare (v : Game P) : Prop :=
  ∀ A B, Disjoint A B → v A + v B ≤ v (A ∪ B)

def deficit (S : Finset P) : ℝ := if S = ∅ then -1 else 0
def surplus (S : Finset P) : ℝ := (S.card : ℝ) - 1 - deficit S

omit [Fintype P] in
lemma disjoint_examples :
    bare (deficit (P:=P)) ∧ bare (surplus (P:=P)) := by
  constructor
  · intro A B _
    by_cases h : A = ∅
    · subst A; simp [deficit]
    by_cases k : B = ∅
    · subst B; simp [deficit]
    simp [deficit,h,k]
  · intro A B hd
    by_cases h : A = ∅
    · subst A; simp [surplus,deficit]
    by_cases k : B = ∅
    · subst B; simp [surplus,deficit]
    simp [surplus,deficit,h,k,card_union_of_disjoint hd]
    linarith

lemma deficit_marginal (i : P) : marginal deficit i = first i := by
  funext π
  have e : before i π = ∅ ↔ (π i).val = 0 := by
    constructor
    · intro h
      by_contra ne
      let a : Fin (Fintype.card P) := ⟨0,lt_of_le_of_lt (Nat.zero_le _) (π i).isLt⟩
      have mem : π.symm a ∈ before i π :=
        mem_filter.mpr ⟨mem_univ _,by rw [π.apply_symm_apply]; exact Nat.pos_of_ne_zero ne⟩
      simp [h] at mem
    · intro h
      ext j
      simp [before,Fin.lt_def,h]
  simp [marginal,deficit,first,e]
  split <;> simp

lemma sum_marginal (i : P) :
    marginal (fun S => deficit S + surplus S) i = fun _ => (1:ℝ) := by
  funext π
  have hi : i ∉ before i π := by simp [before]
  simp only [marginal,surplus,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  ring

lemma complement_V {Ω : Type} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) :
    variance (fun w => 1 - X w) = variance X := by
  have e (w : Ω) : 1 - X w - (1 - 𝔼 u, X u) = -(X w - 𝔼 u, X u) := by ring
  simp only [variance,expect_sub_distrib,Fintype.expect_const,e,neg_sq]

/-- For each n ≥ 2 the unnormalized reading allows complete cancellation.
Each component has variance p(1-p), with p=1/n. -/
theorem without_normalization (i : P) (hn : 2 ≤ Fintype.card P) :
    ∃ v w : Game P, bare v ∧ bare w ∧ v ∅ = -1 ∧ w ∅ = 0 ∧
      0 < uncertainty v i ∧ uncertainty v i = uncertainty w i ∧
      uncertainty (fun S => v S + w S) i = 0 := by
  have same : marginal surplus i = fun π => 1 - first i π := by
    funext π
    rw [←deficit_marginal]
    have e := congrFun (sum_marginal i) π
    simp only [marginal] at e ⊢
    linarith
  refine ⟨deficit,surplus,disjoint_examples.1,disjoint_examples.2,by simp [deficit],
    by simp [surplus,deficit],?_,?_,?_⟩
  · have hn' : (1 : ℝ) < Fintype.card P := by exact_mod_cast hn
    have pm : 0 < 1 / (Fintype.card P : ℝ) := by positivity
    have pp : 1 / (Fintype.card P : ℝ) < 1 := (div_lt_self (by norm_num) hn')
    have id (π) : (first i π)^2 = first i π := by unfold first; split <;> norm_num
    simp only [uncertainty,deficit_marginal,moments,id,first_mean]
    linarith only [mul_pos pm (sub_pos.mpr pp)]
  · rw [uncertainty,uncertainty,same,complement_V,deficit_marginal]
  · simp only [uncertainty,sum_marginal,moments,Fintype.expect_const,sub_self]

#print axioms without_normalization
#print axioms common_zero
#print axioms kargin_2005
#print axioms kargin
end OrderRisk
