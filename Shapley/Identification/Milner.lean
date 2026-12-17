module
public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
open Finset Finset.Colex
open scoped FinsetFamily Classical
noncomputable section
namespace Identification.Milner

/-!
# Milner's bound on intersecting antichains

An intersecting antichain on n points has at most n.choose (n/2 + 1)
members. We give a proof via the Kruskal–Katona and local LYM theorems.
Only the even middle level needs more than the ordinary antichain bound.
-/

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

variable {n k : ℕ} {A : Family n}

lemma initial {A : Family n} (h : IsInitSeg A k) (r : ℕ) (hr : r ≤ A.card) :
    ∃ C : Family n, C ⊆ A ∧ C.card = r ∧ IsInitSeg C k := by
  rcases hr.eq_or_lt with eq|lt
  · exact ⟨A,Subset.rfl,eq.symm,h⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image A toColex (card_pos.mp (Nat.zero_lt_of_lt lt))
  have hs : IsInitSeg (A.erase a) k := by
    refine ⟨fun t ht => h.1 (mem_of_mem_erase ht),?_⟩
    rintro s t hs ⟨order,sz⟩
    have hsa := mem_of_mem_erase hs
    exact mem_erase.mpr ⟨fun e => (hmax s hsa).not_gt (e ▸ order),h.2 hsa ⟨order,sz⟩⟩
  obtain ⟨C,sub,eq,hC⟩ := initial hs r (by rw [card_erase_of_mem ha]; omega)
  exact ⟨C,sub.trans (erase_subset _ _),eq,hC⟩
termination_by A.card
decreasing_by exact card_erase_lt_of_mem ha

/-- Count incident pairs in the shadow, using only the available points U. -/
lemma restricted (U : Finset (Fin n)) (hk : 0 < k) (hc : U.card + 1 = 2*k)
    (h : A ⊆ U.powersetCard k) : A.card ≤ (∂ A).card := by
  have sz : (A : Set (Finset (Fin n))).Sized k := fun _ hs => (mem_powersetCard.mp (h hs)).2
  let i : DecidableRel ((· ⊆ ·) : Finset (Fin n) → Finset (Fin n) → Prop) :=
    fun _ _ => Classical.dec _
  apply Nat.le_of_mul_le_mul_right _ hk
  refine card_mul_le_card_mul' (· ⊆ ·) (fun s hs => ?_) (fun s hs => ?_)
  · rw [←sz hs,←card_image_of_injOn s.erase_injOn]
    apply card_le_card
    simp_rw [image_subset_iff,mem_bipartiteBelow]
    exact fun a ha => ⟨erase_mem_shadow hs ha,erase_subset _ _⟩
  · have d : s ⊆ U := by
      obtain ⟨t,ht,a,_,rfl⟩ := mem_shadow_iff.mp hs
      exact (erase_subset _ _).trans (mem_powersetCard.mp (h ht)).1
    have count : (U \ s).card = k := by
      rw [card_sdiff_of_subset d,sz.shadow hs]
      omega
    rw [←count,←card_image_of_injOn (show Set.InjOn (fun a => insert a s) (↑(U \ s)) from
      (insert_inj_on' s).mono fun a ha => mem_compl.mpr (mem_sdiff.mp ha).2)]
    apply card_le_card
    intro t ht
    rw [mem_bipartiteAbove] at ht
    have info := mem_powersetCard.mp (h ht.1)
    obtain ⟨a,ha,he⟩ := exists_eq_insert_iff.mpr ⟨ht.2,by rw [info.2,sz.shadow hs]; omega⟩
    subst t
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨info.1 (mem_insert_self _ _),ha⟩)

/-- A middle-level family occupying at most half the level has a
shadow of at least the same cardinality. -/
lemma half (hk : 0 < k) (hn : n = 2*k)
    (sz : (A : Set (Finset (Fin n))).Sized k)
    (small : A.card + A.card ≤ n.choose k) : A.card ≤ (∂ A).card := by
  let top : Fin n := ⟨n-1,by omega⟩
  let U := Iio top
  have hc : U.card = n-1 := by rw [Fin.card_Iio]
  have eq : n.choose k = (n-1).choose k + (n-1).choose k := by
    have he : (n-1).choose (k-1) = (n-1).choose k := Nat.choose_symm_of_eq_add (by omega)
    have e := Nat.choose_succ_succ (n-1) (k-1)
    simp only [Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ n by omega),Nat.sub_add_cancel hk,he] at e
    exact e
  have hi : IsInitSeg (U.powersetCard k) k := by
    refine ⟨Set.sized_powersetCard _ _,?_⟩
    intro a b ha hb
    refine mem_powersetCard.mpr ⟨?_,hb.2⟩
    intro x hx
    exact mem_Iio.mpr (Finset.Colex.forall_lt_mono hb.1.le (fun y hy =>
      mem_Iio.mp ((mem_powersetCard.mp ha).1 hy)) x hx)
  obtain ⟨C,sub,hcard,init⟩ := initial hi A.card (by rw [card_powersetCard,hc]; omega)
  have lower := restricted U hk (by omega) sub
  exact hcard.ge.trans (lower.trans (kruskal_katona sz hcard.le init))

/-- Move the large sets down to one level by taking subsets. -/
lemma upper (anti : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))) (k : ℕ)
    (hk : n ≤ 2*k) :
    (A.filter (fun s => k ≤ s.card)).card ≤ (falling k A).card := by
  by_cases le : k ≤ n
  · have eq : A.filter (fun s => k ≤ s.card) =
        (A # k) ∪ A.filter (fun s => k+1 ≤ s.card) := by
      ext s
      simp only [mem_filter,mem_union,mem_slice]
      by_cases h : s ∈ A <;> simp [h]
      omega
    have shadow : (falling (k+1) A).card ≤ (∂ (falling (k+1) A)).card := by
      have e := local_lubell_yamamoto_meshalkin_inequality_mul (sized_falling (k+1) A)
      rw [Fintype.card_fin] at e
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      exact e.trans (Nat.mul_le_mul_left _ (by omega))
    rw [eq,←slice_union_shadow_falling_succ,
      card_union_of_disjoint (IsAntichain.disjoint_slice_shadow_falling anti)]
    exact (card_union_le _ _).trans
      (Nat.add_le_add le_rfl ((upper anti (k+1) (by omega)).trans shadow))
  · have e : A.filter (fun s => k ≤ s.card) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact le ((mem_filter.mp hs).2.trans (card_finset_fin_le s))
    simp [e]
termination_by n+1-k
decreasing_by omega

lemma complement_anti (anti : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))) :
    IsAntichain (· ⊆ ·) (Aᶜˢ : Set (Finset (Fin n))) := by
  intro s hs t ht ne sub
  have h : tᶜ ⊆ sᶜ := compl_le_compl sub
  exact anti (mem_compls.mp ht) (mem_compls.mp hs) (compl_injective.ne ne.symm) h

lemma half_size (hn : n = 2*k)
    (meet : (A : Set (Finset (Fin n))).Intersecting) :
    let B := falling k Aᶜˢ
    B.card + B.card ≤ n.choose k := by
  let B := falling k Aᶜˢ
  have separate : Disjoint B Bᶜˢ := by
    apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨⟨a,ha,sa⟩,_⟩ := mem_falling.mp hs
    obtain ⟨⟨b,hb,sb⟩,_⟩ := mem_falling.mp (mem_compls.mp ht)
    have ea : aᶜ ⊆ sᶜ := compl_le_compl sa
    have eb : bᶜ ⊆ s := by simpa using (compl_le_compl sb)
    exact meet (mem_compls.mp ha) (mem_compls.mp hb)
      (Disjoint.mono ea eb disjoint_compl_left)
  have sz : (B : Set (Finset (Fin n))).Sized k := sized_falling _ _
  have size : ((B ∪ Bᶜˢ : Family n) : Set (Finset (Fin n))).Sized k := by
    rw [coe_union,Set.sized_union]
    exact ⟨sz,by simpa [show n-k = k by omega] using sz.compls⟩
  have count := size.card_le
  rw [card_union_of_disjoint separate,card_compls,Fintype.card_fin] at count
  exact count

lemma no_overlap (anti : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))) :
    Disjoint (falling (k+1) A) (∂ (falling k Aᶜˢ))ᶜˢ := by
  apply disjoint_left.mpr
  intro s hs ht
  obtain ⟨⟨a,ha,sa⟩,_⟩ := mem_falling.mp hs
  obtain ⟨u,hu,hsub,hcard⟩ := mem_shadow_iff_exists_mem_card_add_one.mp (mem_compls.mp ht)
  obtain ⟨⟨b,hb,ub⟩,_⟩ := mem_falling.mp hu
  have bs : bᶜ ⊆ s := by simpa using (compl_le_compl (hsub.trans ub))
  apply anti (mem_compls.mp hb) ha _ (bs.trans sa)
  intro eq
  have e : u ⊆ sᶜ := by
    have ca : aᶜ ⊆ sᶜ := compl_le_compl sa
    rw [←eq,compl_compl] at ca
    exact ub.trans ca
  have := card_le_card e
  omega

lemma split_count (A : Family n) (hn : n = 2*k) :
    A.card = (A.filter (fun s => k+1 ≤ s.card)).card +
      (Aᶜˢ.filter (fun s => k ≤ s.card)).card := by
  have eq : Aᶜˢ.filter (fun s => k ≤ s.card) =
      (A.filter (fun s => ¬ k+1 ≤ s.card))ᶜˢ := by
    ext s
    simp only [mem_filter,mem_compls,card_compl,Fintype.card_fin]
    have : k ≤ s.card ↔ ¬ k+1 ≤ n - s.card := by omega
    rw [this]
  rw [eq,card_compls,card_filter_add_card_filter_not]

lemma even_case (hk : 0 < k) (hn : n = 2*k)
    (meet : (A : Set (Finset (Fin n))).Intersecting)
    (anti : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))) :
    A.card ≤ n.choose (k+1) := by
  let B := falling k Aᶜˢ
  have down : B.card ≤ (∂ B).card := half hk hn (sized_falling _ _) (half_size hn meet)
  have sz : ((falling (k+1) A ∪ (∂ B)ᶜˢ : Family n) :
      Set (Finset (Fin n))).Sized (k+1) := by
    rw [coe_union,Set.sized_union]
    have h : (B : Set (Finset (Fin n))).Sized k := sized_falling _ _
    refine ⟨sized_falling _ _,?_⟩
    simpa [show n - (k-1) = k+1 by omega] using h.shadow.compls
  have bound := sz.card_le
  rw [card_union_of_disjoint (no_overlap anti),card_compls,Fintype.card_fin] at bound
  rw [split_count A hn]
  exact (Nat.add_le_add (upper anti (k+1) (by omega))
    ((upper (complement_anti anti) k (by omega)).trans down)).trans bound

/-- Milner (1968). -/
theorem milner (hn : 0 < n)
    (meet : (A : Set (Finset (Fin n))).Intersecting)
    (anti : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))) :
    A.card ≤ n.choose (n/2+1) := by
  by_cases even : n = 2 * (n/2)
  · exact even_case (by omega) even meet anti
  have e : n.choose (n/2+1) = n.choose (n/2) := Nat.choose_symm_of_eq_add (by omega)
  rw [e]
  simpa using anti.sperner

#print axioms milner
end Identification.Milner
