module
public import Shapley.Bonus.Orders

@[expose] public section
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace Bonus.Lattice

/-!
# Local paths for integer games

The predicate on a plan is equivalent to integral coalition worths.
Only comparisons at integral endpoints, with an integral bonus, will
be assumed. Payouts may have any Borel probability law on real vectors.
-/

variable {P : Type} [Fintype P] [DecidableEq P] {F : Rule P}

def Whole (x : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) = x

def Grid (v : Plan P) : Prop := ∀ T, Whole (v T)

lemma zero : Whole 0 := ⟨0,by simp⟩

lemma one : Whole 1 := ⟨1,by simp⟩

lemma Whole.add {a b} (ha : Whole a) (hb : Whole b) : Whole (a+b) := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact ⟨i+j,Int.cast_add ..⟩

lemma Whole.neg {a} (ha : Whole a) : Whole (-a) := by
  obtain ⟨i,rfl⟩ := ha
  exact ⟨-i,Int.cast_neg ..⟩

lemma Whole.sum {I : Type} (s : Finset I) (x : I → ℝ) (h : ∀ i, Whole (x i)) :
    Whole (∑ i ∈ s, x i) := by
  choose z hz using h
  exact ⟨∑ i ∈ s, z i,by simp [Int.cast_sum,hz]⟩

omit [Fintype P] [DecidableEq P] in
lemma empty : Grid (0 : Plan P) := fun _ => zero

omit [Fintype P] [DecidableEq P] in
lemma Grid.add {v w : Plan P} (hv : Grid v) (hw : Grid w) : Grid (v+w) :=
  fun T => (hv T).add (hw T)

omit [Fintype P] [DecidableEq P] in
lemma Grid.sub {v w : Plan P} (hv : Grid v) (hw : Grid w) : Grid (v-w) := by
  intro T
  rw [Pi.sub_apply, sub_eq_add_neg]
  exact (hv T).add (hw T).neg

omit [Fintype P] in
lemma single (T : Team P) {a} (ha : Whole a) : Grid (Pi.single T a) := by
  intro U
  rw [Pi.single_apply]
  split
  · exact ha
  · exact zero

/-- The grid is exactly the set of integer games in dividend coordinates. -/
theorem grid_iff (v : Plan P) : Grid v ↔ ∀ S, Whole (worth v S) := by
  constructor
  · intro hv S
    apply Whole.sum
    intro T
    split
    · exact hv T
    · exact zero
  · intro hw
    choose w e using hw
    have h0 : w ∅ = 0 := by exact_mod_cast (e ∅).trans (worth_zero v)
    obtain ⟨z,hz⟩ := exists_plan w h0
    have eq : (fun T => (z T : ℝ)) = v := by
      apply worth_inj
      funext S
      have a := congrArg (fun n : ℤ => (n:ℝ)) (congrFun hz S)
      simpa [worth,apply_ite] using a.trans (e S)
    rw [←eq]
    exact fun T => ⟨z T,rfl⟩

lemma quota_grid (k : Rank P) : Grid (quota k) := fun T => ⟨coeff k T,rfl⟩

lemma pairs_grid : Grid (pairs : Plan P) := by
  apply (grid_iff _).mpr
  intro S
  exact ⟨(S.card.choose 2 : ℤ),by simp [worth_pairs]⟩

def Tests (F : Rule P) : Prop :=
  ∀ v, Grid v → ∀ (T : Team P) (a : ℝ), Whole a → 0 < a →
    Match (F.law v) (F.law (v+Pi.single T a))
      (fun x y => ∃ i : ↥T.val, y = x + Pi.single i.val a)

def Agrees (F G : Rule P) : Prop := ∀ v, Grid v → F.law v = G.law v

/-- Reverse a comparison to apply a negative integer change. -/
lemma step (h : Tests F) (v : Plan P) (hv : Grid v) (T : Team P) {a : ℝ} (ha : Whole a)
    {A B : Set (Pay P)} (fa : A.Finite) (fb : B.Finite)
    (ok : ∀ x ∈ A, ∀ i : ↥T.val, x + Pi.single i.val a ∈ B) :
    F.law v A ≤ F.law (v+Pi.single T a) B := by
  rcases lt_trichotomy 0 a with pos|rfl|neg
  · apply (h v hv T a ha pos).bound fa fb
    rintro x _ ⟨i,rfl⟩ hx
    exact ok x hx i
  · simp
    apply measure_mono
    exact fun x hx => by simpa using ok x hx ⟨T.property.choose,T.property.choose_spec⟩
  · have z := (h _ (hv.add (single T ha)) T (-a) ha.neg (neg_pos.mpr neg)).flip
    rw [Pi.single_neg,add_neg_cancel_right] at z
    apply z.bound fa fb
    rintro _ y ⟨i,rfl⟩ hx
    simpa [Pi.single_neg] using ok _ hx i

lemma walk (h : Tests F) {u d : Plan P} (hu : Grid u) (hd : Grid d)
    {A : Set (Pay P)} (fa : A.Finite) (s : Finset (Team P)) :
    F.law u A ≤ F.law (u + ∑ T ∈ s, Pi.single T (d T)) (reach A d s) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,add_zero]
    apply measure_mono
    intro x hx
    obtain ⟨σ⟩ : Nonempty (Selector P) := inferInstance
    exact ⟨x,hx,σ,Set.mem_univ _,by simp⟩
  | @insert T s ht ih =>
    have hs : Grid (∑ U ∈ s, (Pi.single U (d U) : Plan P)) := by
      intro V
      rw [Finset.sum_apply]
      exact Whole.sum _ _ (fun U => single U (hd U) V)
    rw [sum_insert ht,add_comm (Pi.single T (d T) : Plan P),←add_assoc]
    exact ih.trans (step h _ (hu.add hs) T (hd T)
      (reach_finite fa _ _) (reach_finite fa _ _) (advance ht))

lemma path (h : Tests F) {u v : Plan P} (hu : Grid u) (hv : Grid v)
    {A : Set (Pay P)} (fa : A.Finite) :
    F.law u A ≤ F.law v (reach A (v-u) univ) := by
  have e : (∑ T, (Pi.single T ((v-u) T) : Plan P)) = v-u := by
    funext T
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [e,add_sub_cancel] using walk h hu (hv.sub hu) fa univ

lemma supported (h : Tests F) (hz : StartsZero F) {v : Plan P} (hv : Grid v) :
    F.law v (Set.range (award v))ᶜ = 0 := by
  have e := path h empty hv (Set.finite_singleton (0 : Pay P))
  rw [show F.law 0 = Measure.dirac 0 from hz,Measure.dirac_apply_of_mem (by simp),
      sub_zero] at e
  have sub : reach {0} v univ ⊆ Set.range (award v) := by
    rintro _ ⟨x,hx,σ,_,rfl⟩
    dsimp only
    rw [Set.mem_singleton_iff.mp hx,zero_add]
    exact ⟨σ,rfl⟩
  rw [prob_compl_eq_one_sub (Set.finite_range (award v)).measurableSet]
  exact tsub_eq_zero_of_le (e.trans (measure_mono sub))

lemma transfer (h : Tests F) (hz : StartsZero F) {u v : Plan P}
    (hu : Grid u) (hv : Grid v) (A B : Set (Pay P))
    (ok : ∀ σ τ ρ, award u σ ∈ A → award u σ + award (v-u) τ = award v ρ → award v ρ ∈ B) :
    F.law u A ≤ F.law v B := by
  have ha := (Set.finite_range (award u)).inter_of_right A
  rw [←measure_inter_conull (s:=A) (supported h hz hu)]
  apply (path h hu hv ha).trans
  rw [←measure_inter_conull (s:=reach _ _ _) (supported h hz hv)]
  apply measure_mono
  rintro _ ⟨⟨x,⟨hx,σ,rfl⟩,τ,_,rfl⟩,ρ,e⟩
  rw [←e]
  exact ok σ τ ρ hx e.symm

lemma code_law (h : Tests F) (hz : StartsZero F) {z v : Plan P}
    (iz : Grid z) (iv : Grid v) (hc : Code z v) (E : Set (Pay P)) :
    F.law v E = F.law z (award z '' (award v ⁻¹' E)) := by
  apply le_antisymm
  · apply transfer h hz iv iz
    intro σ τ ρ hs e
    have f : award z ρ + award (v-z) τ = award v σ := by
      rw [←e,award_sub,award_sub,add_assoc,sub_add_sub_cancel,sub_self,add_zero]
    have g := hc ρ τ σ f
    subst ρ
    exact ⟨τ,show award v τ ∈ E by rwa [←f,award_sub,add_sub_cancel] at hs,rfl⟩
  · apply transfer h hz iz iv
    intro σ τ ρ hs e
    obtain ⟨σ',hs',eq⟩ := hs
    have g := hc σ τ ρ e
    have g' := hc.injective eq
    subst σ'
    subst τ
    rw [award_sub,add_sub_cancel] at e
    rw [←e]
    exact hs'

#print axioms grid_iff
#print axioms code_law
end Bonus.Lattice
