module
public import Shapley.Uncertainty.Several

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Risk.Law

/-!
# Necessary structure at equality in the sharp two-variable inequality

Transfer the common part of the two excess marginals to either one.
If the initial denominator is optimal, both transfers have to leave it
unchanged. Their average gain is twice the variance of the overlap.
At a positive-mass zero this forces the overlap to vanish almost surely.
-/

variable {Ω : Type} [Fintype Ω] (L : Law Ω)

def Tight (s : Ω → Bool) (f g : Ω → ℝ) : Prop :=
  (1-L.rho s)*(L.V f+L.V g) = L.V (fun w => f w + g w)

def Fits (s : Ω → Bool) (f : Ω → ℝ) : Prop :=
  ∀ w, 0 < L.p w → L.I s w = 0 → f w = 0

def Flat (s : Ω → Bool) (f : Ω → ℝ) : Prop :=
  ∃ c : ℝ, ∀ w, 0 < L.p w → f w = c * L.I s w

def flip (s : Ω → Bool) := fun w => !(s w)

variable {L} {f g : Ω → ℝ} {s : Ω → Bool}

lemma vanishes (hz : f L.z = 0) (h : L.V f = 0) :
    ∀ w, 0 < L.p w → f w = 0 := by
  have e : L.E (fun w => (f w - L.E f)^2) = 0 := by
    have q := L.Vshift f (L.E f)
    rw [h,V,L.Esub,L.Econst,sub_self] at q
    simpa using q
  have point (w) (p : 0 < L.p w) : f w = L.E f :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (L.E_zero (fun _ => sq_nonneg _) e p))
  exact fun w p => (point w p).trans ((point _ L.pos).symm.trans hz)

theorem tight_disjoint (b : L.Balanced s) (u : L.Valid f) (v : L.Valid g) (eq : L.Tight s f g) :
    ∀ w, 0 < L.p w → f w = 0 ∨ g w = 0 := by
  let k := fun w => min (f w) (g w)
  have hk : k L.z = 0 := by simp [k,u.2,v.2]
  have p (w) : 0 ≤ k w := le_min (u.1 w) (v.1 w)
  have ep (w) : f w + k w + (g w - k w) = f w + g w := by ring
  have em (w) : f w - k w + (g w + k w) = f w + g w := by ring
  have plus := L.lower b (fun w => f w + k w) (fun w => g w - k w)
    ⟨fun w => add_nonneg (u.1 w) (p w),by simp [u.2,hk]⟩
    ⟨fun w => sub_nonneg.mpr (min_le_right _ _),by simp [v.2,hk]⟩
  have minus := L.lower b (fun w => f w - k w) (fun w => g w + k w)
    ⟨fun w => sub_nonneg.mpr (min_le_left _ _),by simp [u.2,hk]⟩
    ⟨fun w => add_nonneg (v.1 w) (p w),by simp [v.2,hk]⟩
  unfold Tight at eq
  simp only [ep,em,←eq] at plus minus
  have a := le_of_mul_le_mul_left plus (L.rho1 s)
  have c := le_of_mul_le_mul_left minus (L.rho1 s)
  rw [Vadd,Vsub] at a
  rw [Vsub,Vadd] at c
  have zero : L.V k = 0 := by linarith only [a,c,L.Vnonneg k]
  intro w hw
  have e := vanishes hk zero w hw
  unfold k at e
  rcases le_total (f w) (g w) with t|t
  · exact .inl ((min_eq_left t).symm.trans e)
  exact .inr ((min_eq_right t).symm.trans e)

lemma separated (b : L.Balanced s) (u : L.Valid f) (v : L.Valid g) (eq : L.Tight s f g) :
    ∃ t : Ω → Bool, L.Fits t f ∧ L.Fits (flip t) g := by
  let t := fun w => decide (f w ≠ 0)
  refine ⟨t,?_,?_⟩
  · intro w _ e
    by_cases h : w = L.z
    · exact h.symm ▸ u.2
    by_contra a
    simp [I,t,h,a] at e
  intro w hw e
  by_cases h : w = L.z
  · exact h.symm ▸ v.2
  exact (tight_disjoint b u v eq w hw).resolve_left (fun a => by simp [I,flip,t,h,a] at e)

lemma cross_zero (hf : L.Fits s f) (hg : L.Fits (flip s) g) :
    L.E (fun w => f w * g w) = 0 := by
  apply Eq.trans _ (L.Econst 0)
  apply L.E_eq
  intro w hw
  cases h : s w
  · rw [hf w hw (by simp [I,h]),zero_mul]
  rw [hg w hw (by simp [I,flip,h]),mul_zero]

lemma support_bound (hf : L.Fits s f) :
    (1-L.a s)*(L.E f)^2 ≤ L.a s*L.V f := by
  let F := fun w => if 0 < L.p w then f w else 0
  have a : L.E F = L.E f := L.E_eq (fun _ hp => ite_eq_left hp)
  have e : L.E (fun w => (F w)^2) = L.E (fun w => (f w)^2) :=
    L.E_eq (fun w hp => by simp [F,hp])
  have b := L.supported F s (fun w z => by
    unfold F
    split
    · exact hf w (by assumption) z
    rfl)
  simpa only [V,a,e] using b

lemma support_error (h : L.Fits s f) :
    L.E (fun w => (L.a s * f w - L.E f * L.I s w)^2) =
      L.a s * (L.a s * L.V f - (1-L.a s)*(L.E f)^2) := by
  have a : L.E (fun w => (L.a s * f w - L.E f * L.I s w)^2) =
      L.E (fun w => (L.a s)^2 * f w^2 - (2*L.a s*L.E f)*f w + (L.E f)^2 * L.I s w) := by
    apply L.E_eq
    intro w hw
    by_cases e : L.I s w = 0
    · simp [h w hw e,e]
    have u : L.I s w = 1 := by unfold I at *; split_ifs at * <;> simp_all
    rw [u]
    ring
  rw [a,Eadd,Esub,Escale,Escale,Escale]
  unfold V Law.a
  ring

lemma flat_of_tight (h : L.Fits s f) (tight : (1-L.a s)*(L.E f)^2 = L.a s*L.V f) :
    L.Flat s f := by
  by_cases z : L.a s = 0
  · refine ⟨0,?_⟩
    intro w hw
    have vanish := L.E_zero (L.valid_I s).1 (show L.E (L.I s) = 0 from z) hw
    rw [h w hw vanish,zero_mul]
  have e := support_error h
  rw [tight,sub_self,mul_zero] at e
  refine ⟨L.E f / L.a s,?_⟩
  intro w hw
  have a := sub_eq_zero.mp (sq_eq_zero_iff.mp (L.E_zero (fun _ => sq_nonneg _) e hw))
  rw [div_mul_eq_mul_div,eq_div_iff z,mul_comm]
  exact a

lemma Flat.fits (h : L.Flat s f) : L.Fits s f := by
  obtain ⟨c,a⟩ := h
  exact fun w hw e => by rw [a w hw,e,mul_zero]

lemma Flat.moments (h : L.Flat s f) :
    ∃ c : ℝ, L.E f = c*L.a s ∧ L.V f = c^2 * (L.a s * (1-L.a s)) := by
  obtain ⟨c,a⟩ := h
  have u := L.E_eq a
  have v := L.E_eq (f:=fun w => f w^2) (g:=fun w => (c*L.I s w)^2)
    (fun w p => by rw [a w p])
  refine ⟨c,u.trans (L.Escale _ _),?_⟩
  have eq : L.V f = L.V (fun w => c*L.I s w) := by rw [V,V,u,v]
  rw [eq,Vscale,indicator_V]

#print axioms tight_disjoint
#print axioms flat_of_tight
end Risk.Law
