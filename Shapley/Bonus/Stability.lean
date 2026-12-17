module
public import Shapley.Bonus.Orders
public import Mathlib.Tactic.Ring

@[expose] public section
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace Bonus.Stability
variable {P : Type} [Fintype P] [DecidableEq P]
variable {F : Rule P} {ε γ δ : ℝ≥0∞}

/-!
# Stability under imperfect matchings

The conclusion bounds total variation by bounding every event. We compare
probabilities directly, without constructing regular conditional laws.
-/

def ApproxMatch (μ ν : Measure (Pay P)) (R : Pay P → Pay P → Prop) (ε : ℝ≥0∞) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (m : Measure Ω) (X Y : Ω → Pay P),
    Measurable X ∧ Measurable Y ∧ m.map X = μ ∧ m.map Y = ν ∧
    m {a | ¬ R (X a) (Y a)} ≤ ε

def LocalError (F : Rule P) (ε : ℝ≥0∞) : Prop :=
  ∀ (v : Plan P) (T : Team P) (a : ℝ), 0 < a →
    ApproxMatch (F.law v) (F.law (v+Pi.single T a))
      (fun x y => ∃ i : ↥T.val, y = x + Pi.single i.val a) ε

def VotingError (F : Rule P) (γ : ℝ≥0∞) : Prop :=
  ∀ k, F.law (quota k) {x | ¬ ∀ i, 0 ≤ x i} ≤ γ

def SymmetryError (F : Rule P) (δ : ℝ≥0∞) : Prop :=
  ∀ E : Set (Pay P), MeasurableSet E →
    F.law pairs E ≤
      (∑ e : Equiv.Perm P, uniform P * F.law pairs ((fun x => x ∘ e) ⁻¹' E)) + δ

omit [DecidableEq P] in
lemma ApproxMatch.bound {μ ν : Measure (Pay P)} {R : Pay P → Pay P → Prop}
    (h : ApproxMatch μ ν R ε) {A B : Set (Pay P)} (ha : A.Finite) (hb : B.Finite)
    (hr : ∀ x y, R x y → x ∈ A → y ∈ B) : μ A ≤ ν B + ε := by
  obtain ⟨Ω,inst,m,X,Y,hX,hY,rfl,rfl,he⟩ := h
  rw [Measure.map_apply hX ha.measurableSet,Measure.map_apply hY hb.measurableSet]
  have sub : X ⁻¹' A ⊆ (Y ⁻¹' B) ∪ {z | ¬ R (X z) (Y z)} :=
    fun z hz => or_iff_not_imp_right.mpr fun e => hr _ _ (not_not.mp e) hz
  exact (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add le_rfl he))

omit [Fintype P] [DecidableEq P] in
lemma ApproxMatch.flip {μ ν : Measure (Pay P)} {R : Pay P → Pay P → Prop}
    (h : ApproxMatch μ ν R ε) : ApproxMatch ν μ (fun x y => R y x) ε := by
  obtain ⟨Ω,inst,m,X,Y,hX,hY,rfl,rfl,he⟩ := h
  exact ⟨Ω,inst,m,Y,X,hY,hX,rfl,rfl,he⟩

lemma step (h : LocalError F ε) (v : Plan P) (T : Team P) (a : ℝ)
    {A B : Set (Pay P)} (ha : A.Finite) (hb : B.Finite)
    (ok : ∀ x ∈ A, ∀ i : ↥T.val, x + Pi.single i.val a ∈ B) :
    F.law v A ≤ F.law (v + Pi.single T a) B + ε := by
  rcases lt_trichotomy 0 a with pos|rfl|neg
  · apply (h v T a pos).bound ha hb
    rintro x _ ⟨i,rfl⟩ hx
    exact ok _ hx i
  · simp only [Pi.single_zero,add_zero]
    apply le_trans _ (le_add_right le_rfl)
    apply measure_mono
    intro x hx
    simpa using ok x hx ⟨T.property.choose,T.property.choose_spec⟩
  · have z := (h (v + Pi.single T a) T (-a) (neg_pos.mpr neg)).flip
    rw [Pi.single_neg,add_neg_cancel_right] at z
    apply z.bound ha hb
    rintro _ y ⟨i,rfl⟩ hx
    simpa [Pi.single_neg] using ok _ hx i

lemma walk (h : LocalError F ε) (v d : Plan P) {A : Set (Pay P)} (ha : A.Finite)
    (s : Finset (Team P)) :
    F.law v A ≤ F.law (v + ∑ T ∈ s, Pi.single T (d T)) (reach A d s) + s.card*ε := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,add_zero,card_empty,Nat.cast_zero,zero_mul]
    apply measure_mono
    intro x hx
    obtain ⟨σ⟩ : Nonempty (Selector P) := inferInstance
    exact ⟨x,hx,σ,Set.mem_univ _,by simp⟩
  | @insert T s ht ih =>
    rw [sum_insert ht,add_comm (Pi.single T (d T) : Plan P),←add_assoc,card_insert_of_notMem ht,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ ε,←add_assoc]
    apply ih.trans
    exact add_le_add (step h _ T _ (reach_finite ha _ _) (reach_finite ha _ _) (advance ht)) le_rfl

def cost (P : Type) [Fintype P] [DecidableEq P] (ε : ℝ≥0∞) :=
  (Fintype.card (Team P) : ℝ≥0∞)*ε

lemma walk_all (h : LocalError F ε) (u v : Plan P) {A : Set (Pay P)} (ha : A.Finite) :
    F.law u A ≤ F.law v (reach A (v-u) univ) + cost P ε := by
  have e : (∑ T, (Pi.single T ((v-u) T) : Plan P)) = v-u := by
    funext T
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [e,add_sub_cancel,cost,card_univ] using walk h u (v-u) ha univ

lemma support (h : LocalError F ε) (hz : StartsZero F) (v : Plan P) :
    F.law v (Set.range (award v))ᶜ ≤ cost P ε := by
  have e := walk_all h 0 v (Set.finite_singleton (0 : Pay P))
  rw [show F.law 0 = Measure.dirac 0 from hz,Measure.dirac_apply_of_mem (by simp),
      sub_zero] at e
  have sup : reach {0} v univ ⊆ Set.range (award v) := by
    rintro _ ⟨x,hx,σ,_,rfl⟩
    dsimp only
    rw [Set.mem_singleton_iff.mp hx,zero_add]
    exact ⟨σ,rfl⟩
  rw [prob_compl_eq_one_sub (Set.finite_range (award v)).measurableSet,tsub_le_iff_right,add_comm]
  exact e.trans (add_le_add (measure_mono sup) le_rfl)

lemma restrict (h : LocalError F ε) (hz : StartsZero F) (v : Plan P) (A : Set (Pay P)) :
    F.law v A ≤ F.law v (A ∩ Set.range (award v)) + cost P ε := by
  have sub : A ⊆ (A ∩ Set.range (award v)) ∪ (Set.range (award v))ᶜ :=
    fun x hx => by by_cases e : x ∈ Set.range (award v); exact .inl ⟨hx,e⟩; exact .inr e
  exact (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add le_rfl (support h hz v)))

/-- Two paths, from the auxiliary game to a target and from zero to the target. -/
lemma transport (h : LocalError F ε) (hz : StartsZero F) (u v : Plan P)
    (s : Set (Selector P)) (B : Set (Pay P))
    (ok : ∀ σ ∈ s, ∀ τ ρ, award u σ + award (v-u) τ = award v ρ → award v ρ ∈ B) :
    F.law u (award u '' s) ≤ F.law v B + 2*cost P ε := by
  apply (walk_all h u v ((Set.toFinite s).image (award u))).trans
  rw [two_mul,←add_assoc]
  apply add_le_add _ le_rfl
  apply (restrict h hz v _).trans
  apply add_le_add _ le_rfl
  apply measure_mono
  rintro _ ⟨⟨x,⟨σ,hσ,rfl⟩,τ,_,rfl⟩,ρ,e⟩
  rw [←e]
  exact ok σ hσ τ ρ e.symm


/-- Going from an unconstrained target back to a code costs one
additional comparison path, for the starting support. -/
lemma back (h : LocalError F ε) (hz : StartsZero F)
    {z v : Plan P} (hc : Code z v) (E : Set (Pay P)) :
    F.law v E ≤ F.law z (award z '' (award v ⁻¹' E)) + 3*cost P ε := by
  have t := transport h hz v z (award v ⁻¹' E) (award z '' (award v ⁻¹' E)) (by
    intro σ hs τ ρ e
    have f : award z ρ + award (v-z) τ = award v σ := by
      rw [←e,award_sub,award_sub,add_assoc,sub_add_sub_cancel,sub_self,add_zero]
    have g := hc ρ τ σ f
    subst ρ
    change award v σ ∈ E at hs
    exact ⟨τ,show award v τ ∈ E by rwa [←f,award_sub,add_sub_cancel] at hs,rfl⟩)
  rw [Set.image_preimage_eq_inter_range] at t
  apply (restrict h hz v E).trans
  apply (add_le_add t le_rfl).trans
  apply le_of_eq
  ring

lemma forward (h : LocalError F ε) (hz : StartsZero F)
    {z v : Plan P} (hc : Code z v) (s : Set (Selector P)) (B : Set (Pay P))
    (ok : ∀ σ ∈ s, award v σ ∈ B) :
    F.law z (award z '' s) ≤ F.law v B + 2*cost P ε := by
  apply transport h hz z v s B
  intro σ hs τ ρ e
  have g := hc σ τ ρ e
  subst τ
  rw [award_sub,add_sub_cancel] at e
  rw [←e]
  exact ok σ hs

/-- All selectors that would incur any negative quota payment. -/
lemma voting (h : LocalError F ε) (hz : StartsZero F) (hQ : VotingError F γ)
    {z : Plan P} (hq : ∀ k, Code z (quota k)) :
    F.law z (award z '' {σ | ¬ Good σ}) ≤
      (Fintype.card P:ℝ≥0∞) * (γ+2*cost P ε) := by
  let B : Rank P → Set (Selector P) := fun k => {σ | ¬ ∀ i, 0 ≤ award (quota k) σ i}
  have le (k : Rank P) : F.law z (award z '' B k) ≤ γ+2*cost P ε := by
    apply (forward h hz (hq k) (B k) {x | ¬ ∀ i, 0 ≤ x i} (fun _ h => h)).trans
    exact add_le_add (hQ k) le_rfl
  have sub : award z '' {σ | ¬ Good σ} ⊆ ⋃ k ∈ univ, award z '' B k := by
    rintro _ ⟨σ,hσ,rfl⟩
    change ¬∀ k, ∀ i, 0 ≤ award (quota k) σ i at hσ
    obtain ⟨k,hk⟩ := not_forall.mp hσ
    exact Set.mem_iUnion₂.mpr ⟨k,mem_univ _,σ,hk,rfl⟩
  apply (measure_mono sub).trans
  apply (measure_biUnion_finset_le _ _).trans
  apply (sum_le_sum (fun k _ => le k)).trans
  simp [Rank,mul_add]

/-- Rank vectors encoding orders. -/
def rankCode (π : Order P) := award pairs (last π)

lemma rank_inj : Function.Injective (rankCode (P:=P)) := by
  intro π τ e
  ext i
  have u := congrFun e i
  simp only [rankCode,ranks] at u
  exact Nat.cast_injective u

lemma preimage_code (s : Set (Order P)) (e : Equiv.Perm P) :
    (fun x : Pay P => x ∘ e) ⁻¹' (rankCode '' s) =
    (fun π => rankCode π ∘ e.symm) '' s := by
  ext x
  constructor
  · rintro ⟨π,hπ,eq⟩
    exact ⟨π,hπ,by change rankCode π ∘ e.symm = x; rw [eq]; ext i; simp⟩
  · rintro ⟨π,hπ,rfl⟩
    exact ⟨π,hπ,by ext i; simp⟩

lemma rank_mass (μ : Measure (Pay P)) [IsProbabilityMeasure μ] (π : Order P) :
    ∑ e : Equiv.Perm P, μ {rankCode π ∘ e.symm} ≤ 1 := by
  have inj : Function.Injective (fun e : Equiv.Perm P => rankCode π ∘ e.symm) := by
    intro e f eq
    have he : e.symm = f.symm := by
      ext i
      apply π.injective
      apply Fin.ext
      have q := congrFun eq i
      simp only [Function.comp_apply,rankCode,ranks] at q
      exact Nat.cast_injective (R:=ℝ) q
    exact congrArg (fun e : Equiv.Perm P => e.symm) he
  have t := image_sum inj μ Set.univ
  simp only [Set.mem_univ,ite_true] at t
  rw [←t]
  exact prob_le_one

lemma symmetrize (μ : Measure (Pay P)) [IsProbabilityMeasure μ] (s : Set (Order P)) :
    (∑ e : Equiv.Perm P, uniform P *
      μ ((fun x => x ∘ e) ⁻¹' (rankCode '' s))) ≤
       ∑ π : Order P, if π ∈ s then uniform P else 0 := by
  have inj (e : Equiv.Perm P) : Function.Injective (fun π : Order P => rankCode π ∘ e.symm) := by
    intro π τ eq
    apply rank_inj
    funext i
    simpa using congrFun eq (e i)
  simp only [preimage_code,image_sum (inj _) μ s,Finset.mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro π _
  by_cases hp : π ∈ s
  · simp only [hp,ite_true,←Finset.mul_sum]
    simpa using mul_le_mul_of_nonneg_left (rank_mass μ π) (show 0 ≤ uniform P from zero_le)
  · simp [hp]


lemma pair_test (h : LocalError F ε) (hz : StartsZero F)
    (hS : SymmetryError F δ) {z : Plan P} (hc : Code z pairs)
    (v : Plan P) (E : Set (Pay P)) :
    F.law z (award z '' {σ | award v σ ∈ E ∧ Good σ}) ≤
      (randomOrder P).law v E + δ + 2*cost P ε := by
  let s : Set (Order P) := {π | award v (last π) ∈ E}
  apply (forward h hz hc _ (rankCode '' s) ?_).trans
  · apply add_le_add _ le_rfl
    apply (hS _ ((Set.toFinite s).image rankCode).measurableSet).trans
    apply add_le_add _ le_rfl
    simp only [randomOrder,mix_apply,marginal_eq]
    exact symmetrize _ s
  · intro σ hs
    obtain ⟨π,rfl⟩ := order_of_good hs.2
    exact ⟨π,hs.1,rfl⟩

/-- First compare on a single event. The cost is
(2n+5) times the number of dividends times the local error, plus the
combined quota and symmetry errors. -/
def budget (P : Type) [Fintype P] [DecidableEq P] (ε γ δ : ℝ≥0∞) : ℝ≥0∞ :=
  (2*(Fintype.card P:ℝ≥0∞)+5)*cost P ε + Fintype.card P*γ + δ

lemma event (h : LocalError F ε) (hz : StartsZero F)
    (hQ : VotingError F γ) (hS : SymmetryError F δ) (v : Plan P) (E : Set (Pay P)) :
    F.law v E ≤ (randomOrder P).law v E + budget P ε γ δ := by
  obtain ⟨z,ok⟩ := separating (insert v (insert pairs (univ.image (@quota P _ _))))
  have cv := ok v (by simp)
  have cb := ok pairs (by simp)
  have cq (k : Rank P) := ok (quota k) (mem_insert_of_mem
    (mem_insert_of_mem (mem_image_of_mem quota (mem_univ k))))
  apply (back h hz cv E).trans
  have sub : award z '' (award v ⁻¹' E) ⊆
      award z '' {σ | award v σ ∈ E ∧ Good σ} ∪ award z '' {σ | ¬ Good σ} := by
    rintro _ ⟨σ,hσ,rfl⟩
    by_cases g : Good σ
    · exact .inl ⟨σ,⟨hσ,g⟩,rfl⟩
    · exact .inr ⟨σ,g,rfl⟩
  have le := ((measure_mono (μ:=F.law z) sub).trans (measure_union_le _ _)).trans
    (add_le_add (pair_test h hz hS cb v E) (voting h hz hQ cq))
  apply (add_le_add le le_rfl).trans
  apply le_of_eq
  unfold budget
  ring

/-- Both bounds on every measurable event, equivalently the stated
total variation bound. -/
theorem stability (h : LocalError F ε) (hz : StartsZero F)
    (hQ : VotingError F γ) (hS : SymmetryError F δ) (v : Plan P)
    (E : Set (Pay P)) (hE : MeasurableSet E) :
    F.law v E ≤ (randomOrder P).law v E + budget P ε γ δ ∧
    (randomOrder P).law v E ≤ F.law v E + budget P ε γ δ := by
  refine ⟨event h hz hQ hS _ _,?_⟩
  have e := event h hz hQ hS v Eᶜ
  have z := prob_compl_eq_one_sub (μ:=(randomOrder P).law v) hE.compl
  rw [compl_compl] at z
  rw [z,tsub_le_iff_right]
  calc
    1 = F.law v E + F.law v Eᶜ := by rw [measure_add_measure_compl hE,measure_univ]
    _ ≤ F.law v E + ((randomOrder P).law v Eᶜ + budget P ε γ δ) := add_le_add le_rfl e
    _ = _ := by ac_rfl

lemma team_card (P : Type) [Fintype P] [DecidableEq P] :
    Fintype.card (Team P) = 2 ^ Fintype.card P - 1 := by
  let e : Team P ≃ {T : Finset P // ¬ T = ∅} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => nonempty_iff_ne_empty)
  rw [Fintype.card_congr e,Fintype.card_subtype_compl,Fintype.card_finset]
  simp

#print axioms stability
#print axioms team_card
end Bonus.Stability
