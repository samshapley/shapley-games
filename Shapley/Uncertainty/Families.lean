module
public import Shapley.Uncertainty.Several
public import Shapley.Uncertainty.Realization

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Risk.Law

/-! # The several-game bound and equality criterion for actual games -/

variable {P J : Type} [Fintype P] [DecidableEq P] [Fintype J]
variable (L : Law (Finset P)) (v : J → Game P)

omit [Fintype P] in
lemma D_sum : D (∑ j, v j) = joined (fun j => D (v j)) := by
  funext S
  simp only [joined,D,Finset.sum_apply,sum_sub_distrib]

def centered (v : J → Game P) (i : J) (A : Finset P) := D (v i) A - v i {none}

lemma center_sum :
    L.V (joined (centered v)) = L.V (D (∑ j, v j)) := by
  have e : joined (centered v) =
      fun A => D (∑ j, v j) A - ∑ j, v j {none} := by
    rw [D_sum]
    funext A
    simp only [joined,centered,sum_sub_distrib]
  rw [e,Vshift]

lemma center_terms :
    ∑ i, L.V (centered v i) = ∑ i, L.V (D (v i)) := by
  apply sum_congr rfl
  intro i _
  exact L.Vshift _ _

theorem many_games (hz : L.z = ∅) (hk : 2 ≤ Fintype.card J)
    (hv : ∀ i, OrderRisk.superadditive (v i)) :
    ((Fintype.card J:ℝ)*L.p L.z/((Fintype.card J:ℝ)-1+L.p L.z)) *
      ∑ i, L.V (D (v i)) ≤ L.V (D (∑ i, v i)) := by
  rw [←center_terms,←center_sum]
  exact L.many (centered v) hk (fun i => L.valid_excess hz (hv i))

theorem equality_games (hz : L.z = ∅) (hk : 2 ≤ Fintype.card J) :
    L.EqualSplit J ↔ ∃ u : J → Game P, (∀ i, OrderRisk.superadditive (u i)) ∧
      0 < L.V (D (∑ i, u i)) ∧
      ((Fintype.card J:ℝ)*L.p L.z/((Fintype.card J:ℝ)-1+L.p L.z)) *
        ∑ i,L.V (D (u i)) = L.V (D (∑ i, u i)) := by
  rw [L.equality hk]
  constructor
  · rintro ⟨f,valid,pos,eq⟩
    refine ⟨fun i => realize (f i),fun i => real_super (valid i).1 (hz ▸ (valid i).2),?_⟩
    simpa only [D_sum,realizes] using And.intro pos eq
  · rintro ⟨u,valid,pos,eq⟩
    refine ⟨centered u,fun i => L.valid_excess hz (valid i),?_⟩
    rw [center_sum,center_terms]
    exact ⟨pos,eq⟩

#print axioms many_games
#print axioms equality_games
end Risk.Law
