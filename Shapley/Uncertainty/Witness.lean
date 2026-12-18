module
public import Shapley.Uncertainty.Labels
public import Shapley.Uncertainty.Families

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Risk

/-!
# Attaining games and the degenerate predecessor law

An inequality holding with the best possible coefficient need not
a priori be attained. Here we supply nonconstant attaining pairs, first
for any finite predecessor law, then for any player under uniform orders.
The separate weighted-variance statement also covers mass one at ∅.
-/

namespace Law
variable {P : Type} [Fintype P] [DecidableEq P]

theorem attaining_games (L : Law (Finset P)) (hz : L.z = ∅) (s : Finset P → Bool) :
    ∃ v w : Game P, OrderRisk.superadditive v ∧ OrderRisk.superadditive w ∧
      0 < L.V (D v) + L.V (D w) ∧
      (1-L.rho s) * (L.V (D v) + L.V (D w)) = L.V (D (v+w)) := by
  obtain ⟨f,g,hf,hg,p,e⟩ := L.saturated s
  refine ⟨realize f,realize g,real_super hf.1 (hz ▸ hf.2),real_super hg.1 (hz ▸ hg.2),?_⟩
  simpa only [D_add,realizes] using And.intro p e

end Law

namespace Balance
variable {P : Type} [Fintype P] [DecidableEq P]

theorem attaining_orders (hp : 0 < Fintype.card P) :
    ∃ v w : Game P, OrderRisk.superadditive v ∧ OrderRisk.superadditive w ∧
      0 < OrderRisk.uncertainty v none + OrderRisk.uncertainty w none ∧
      coefficient (Fintype.card P) *
        (OrderRisk.uncertainty v none + OrderRisk.uncertainty w none) =
          OrderRisk.uncertainty (v+w) none := by
  obtain ⟨s,_,e⟩ := attained P hp
  obtain ⟨v,w,hv,hw,pos,eq⟩ := (measure P hp).attaining_games rfl s
  have a := (measure P hp).masses s
  rw [z_mass] at a
  unfold Law.rho at eq
  rw [ratio_identity _ _ (q (Fintype.card P)) _ a e] at eq
  refine ⟨v,w,hv,hw,?_⟩
  simpa only [variance hp,coefficient] using And.intro pos eq

open OrderRisk.Labels in
theorem witnesses (i : P) (n : 2 ≤ Fintype.card P) :
    ∃ v w : OrderRisk.Game P, OrderRisk.superadditive v ∧ OrderRisk.superadditive w ∧
      0 < OrderRisk.uncertainty v i + OrderRisk.uncertainty w i ∧
      coefficient (Fintype.card P - 1) *
        (OrderRisk.uncertainty v i + OrderRisk.uncertainty w i) =
          OrderRisk.uncertainty (v+w) i := by
  have pop := population i
  let e := (Equiv.optionSubtypeNe i).symm
  have ei : e i = none := e.apply_symm_apply none
  obtain ⟨v,w,hv,hw,pos,eq⟩ := attaining_orders (P:=Others i) (by omega)
  refine ⟨pull e v,pull e w,preserves e hv,preserves e hw,?_⟩
  rw [show pull e v + pull e w = pull e (v+w) from rfl,variance_eq,variance_eq,
    variance_eq,ei,show Fintype.card P - 1 = Fintype.card (Others i) by omega]
  exact ⟨pos,eq⟩

end Balance

namespace Weighted
variable {P J : Type} [Fintype P] [DecidableEq P] [Fintype J]

def variance {Ω : Type} [Fintype Ω] (p f : Ω → ℝ) :=
  ∑ x, p x * (f x - ∑ y, p y * f y)^2

lemma eq_V {Ω : Type} [Fintype Ω] (L : Law Ω) (f : Ω → ℝ) :
    variance L.p f = L.V f := by
  have e : variance L.p f =
      L.E (fun w => f w ^ 2 - (2*L.E f) * f w + (L.E f)^2) := by
    change (∑ w, L.p w * (f w - L.E f)^2) = _
    apply sum_congr rfl
    intro w _
    ring
  rw [e,L.Eadd,L.Esub,L.Escale,L.Econst]
  unfold Law.V
  ring

lemma point_mass {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (tot : ∑ x, p x = 1) (z : Ω) (hz : p z = 1) (f : Ω → ℝ) :
    variance p f = 0 := by
  have a : ∑ x ∈ univ.erase z, p x = 0 := by
    have e := sum_erase_add univ p (mem_univ z)
    rw [tot,hz] at e
    linarith
  have h : ∀ x, x ≠ z → p x = 0 := fun x ne =>
    (sum_eq_zero_iff_of_nonneg (fun y _ => hp y)).mp a x (mem_erase.mpr ⟨ne,mem_univ _⟩)
  have avg : (∑ x, p x * f x) = f z := by
    rw [sum_eq_single_of_mem z (mem_univ _) (fun y _ ne => by rw [h _ ne,zero_mul]),hz,one_mul]
  unfold variance
  rw [avg]
  refine sum_eq_zero fun x _ => ?_
  by_cases ne : x = z
  · simp [ne]
  simp [h x ne]

theorem many (p : Finset P → ℝ) (hp : ∀ x, 0 ≤ p x) (tot : ∑ x, p x = 1)
    (pos : 0 < p ∅) (v : J → Game P) (hk : 2 ≤ Fintype.card J)
    (hv : ∀ j, OrderRisk.superadditive (v j)) :
    ((Fintype.card J:ℝ)*p ∅/((Fintype.card J:ℝ)-1+p ∅)) *
      ∑ j, variance p (D (v j)) ≤ variance p (D (∑ j, v j)) := by
  have a : p ∅ ≤ 1 := (single_le_sum (fun x _ => hp x) (mem_univ ∅)).trans_eq tot
  rcases a.eq_or_lt with e|lt
  · simp [point_mass p hp tot ∅ e]
  let L : Law (Finset P) := ⟨p,∅,hp,tot,pos,lt⟩
  have same (f : Finset P → ℝ) : variance p f = L.V f := eq_V L f
  simp only [same]
  exact L.many_games v rfl hk hv

#print axioms many
end Weighted
#print axioms Law.attaining_games
#print axioms Balance.witnesses
end Risk
