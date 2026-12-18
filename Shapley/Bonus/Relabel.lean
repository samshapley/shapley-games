module
public import Shapley.Bonus.Orders

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Bonus.Label

/-!
# Relabeling players

Transport both a plan and an allocation along a permutation of the player
labels. A simultaneous change of labels also permutes the space of
selectors, and separately the space of orders.
-/

variable {P : Type}

def team (e : Equiv.Perm P) : Equiv.Perm (Team P) :=
  Equiv.subtypeEquiv e.finsetCongr (by
    intro T
    change T.Nonempty ↔ (T.map e.toEmbedding).Nonempty
    exact map_nonempty.symm)

lemma team_val (e : Equiv.Perm P) (T : Team P) :
    (team e T).val = T.val.map e.toEmbedding := rfl

lemma mem_team (e : Equiv.Perm P) (T : Team P) (i : P) :
    e i ∈ (team e T).val ↔ i ∈ T.val := by
  rw [team_val,mem_map_equiv,e.symm_apply_apply]

def member (e : Equiv.Perm P) (T : Team P) : ↥T.val ≃ ↥(team e T).val :=
  Equiv.subtypeEquiv e (fun i => (mem_team e T i).symm)

def choices (e : Equiv.Perm P) : Equiv.Perm (Selector P) :=
  Equiv.piCongr (W:=fun T : Team P => ↥T.val) (Z:=fun T : Team P => ↥T.val)
    (team e) (member e)

lemma choices_apply (e : Equiv.Perm P) (σ : Selector P) (T : Team P) :
    (choices e σ (team e T)).val = e (σ T).val := by
  rw [choices,Equiv.piCongr_apply_apply]
  rfl

def plan (e : Equiv.Perm P) (v : Plan P) : Plan P := fun T => v ((team e).symm T)

lemma plan_apply (e : Equiv.Perm P) (v : Plan P) (T : Team P) :
    plan e v (team e T) = v T := by simp [plan]

lemma swap_team [DecidableEq P] (T : Team P) (x y : ↥T.val) :
    team (Equiv.swap x.val y.val) T = T := by
  apply Subtype.ext
  ext i
  rw [team_val,mem_map_equiv,Equiv.symm_swap]
  by_cases ix : i = x.val
  · rw [ix,Equiv.swap_apply_left]
    exact iff_of_true y.property x.property
  by_cases iy : i = y.val
  · rw [iy,Equiv.swap_apply_right]
    exact iff_of_true x.property y.property
  rw [Equiv.swap_apply_of_ne_of_ne ix iy]

variable [Fintype P]

def order (e : Equiv.Perm P) : Equiv.Perm (Order P) :=
  e.equivCongr (Equiv.refl _)

lemma order_apply (e : Equiv.Perm P) (π : Order P) (i : P) :
    order e π (e i) = π i := by simp [order]

lemma last_apply (e : Equiv.Perm P) (π : Order P) (T : Team P) :
    (last (order e π) (team e T)).val = e (last π T).val := by
  let i := last (order e π) (team e T)
  have hi : e.symm i.val ∈ T.val := mem_map_equiv.mp (show i.val ∈ T.val.map e.toEmbedding
    from i.property)
  have h1 := last_le π T ⟨e.symm i.val,hi⟩
  have h2 := last_le (order e π) (team e T) (member e T (last π T))
  change order e π (e (last π T).val) ≤ order e π i.val at h2
  rw [order_apply] at h2
  change π (last π T).val ≤ π (e.symm i.val) at h2
  exact (e.symm_apply_eq.mp (π.injective (le_antisymm h1 h2)))

lemma last_equivariant (e : Equiv.Perm P) (π : Order P) :
    last (order e π) = choices e (last π) := by
  funext U
  obtain ⟨T,rfl⟩ := (team e).surjective U
  exact Subtype.ext ((last_apply e π T).trans (choices_apply e (last π) T).symm)

variable [DecidableEq P]

lemma award_at (e : Equiv.Perm P) (v : Plan P) (σ : Selector P) (i : P) :
    award (plan e v) (choices e σ) (e i) = award v σ i := by
  simp only [award,Finset.sum_apply,Pi.single_apply]
  symm
  apply Fintype.sum_equiv (team e)
  intro T
  simp only [choices_apply,plan_apply,e.injective.eq_iff]

lemma award_eq (e : Equiv.Perm P) (v : Plan P) (σ : Selector P) :
    award (plan e v) (choices e σ) = award v σ ∘ e.symm := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [award_at,Function.comp_apply,e.symm_apply_apply]

lemma worth_eq (e : Equiv.Perm P) (v : Plan P) (S : Finset P) :
    worth (plan e v) (S.map e.toEmbedding) = worth v S := by
  unfold worth
  symm
  apply Fintype.sum_equiv (team e)
  intro T
  simp only [plan_apply,team_val,map_subset_map]

lemma fixed_pairs (e : Equiv.Perm P) : plan e pairs = pairs := by
  apply worth_inj
  funext U
  obtain ⟨S,rfl⟩ := e.finsetCongr.surjective U
  rw [Equiv.finsetCongr_apply,worth_eq,worth_pairs,worth_pairs,card_map]

def Equivariant (F : Rule P) : Prop :=
  ∀ (e : Equiv.Perm P) (v : Plan P) (E : Set (Pay P)),
    F.law (plan e v) E = F.law v ((fun x => x ∘ e.symm) ⁻¹' E)

lemma Equivariant.symmetric {F : Rule P} (h : Equivariant F) : Symmetric F := by
  intro e E
  simpa only [fixed_pairs,Equiv.symm_symm] using (h e.symm pairs E).symm

#print axioms last_equivariant
#print axioms award_eq
end Bonus.Label
