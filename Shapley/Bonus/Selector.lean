module
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace Bonus

/-!
# Local matchings of bonuses force a common random selector

Coordinates of a plan are the Harsanyi dividends. A change in one
coordinate adds a unanimity game. The law is allowed to be an arbitrary
Borel probability on payout vectors. Each pairwise comparison may have
its own probability space and its own coupling.
-/

abbrev Team (P : Type) := {T : Finset P // T.Nonempty}
abbrev Plan (P : Type) := Team P → ℝ
abbrev Pay (P : Type) := P → ℝ
abbrev Selector (P : Type) := ∀ T : Team P, ↥T.val

variable {P : Type} [Fintype P] [DecidableEq P]

instance : Nonempty (Selector P) :=
  ⟨fun T => ⟨T.property.choose,T.property.choose_spec⟩⟩

/-- Each dividend is assigned to one member. -/
def award (v : Plan P) (σ : Selector P) : Pay P :=
  ∑ T : Team P, Pi.single (σ T).val (v T)

@[simp] lemma award_zero (σ : Selector P) : award 0 σ = 0 := by simp [award]

lemma award_add (v w : Plan P) (σ : Selector P) :
    award (v+w) σ = award v σ + award w σ := by
  simp only [award,Pi.add_apply,Pi.single_add,sum_add_distrib]

lemma award_sub (v w : Plan P) (σ : Selector P) :
    award (v-w) σ = award v σ - award w σ := by
  simp only [award,Pi.sub_apply,sub_eq_add_neg,Pi.single_add,Pi.single_neg,
    sum_add_distrib,sum_neg_distrib]

@[simp] lemma award_single (T : Team P) (a : ℝ) (σ : Selector P) :
    award (Pi.single T a) σ = Pi.single (σ T).val a := by
  unfold award
  rw [Finset.sum_eq_single T]
  · simp
  · intro U _ h
    rw [Pi.single_eq_of_ne h]
    simp
  · simp

structure Rule (P : Type) [Fintype P] where
  law : Plan P → Measure (Pay P)
  prob : ∀ v, IsProbabilityMeasure (law v)

attribute [instance] Rule.prob

/-- An actual matching of two lotteries, with an almost sure restriction. -/
def Match (μ ν : Measure (Pay P)) (R : Pay P → Pay P → Prop) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (m : Measure Ω) (X Y : Ω → Pay P),
    Measurable X ∧ Measurable Y ∧ m.map X = μ ∧ m.map Y = ν ∧
    ∀ᵐ ω ∂m, R (X ω) (Y ω)

def Local (F : Rule P) : Prop :=
  ∀ (v : Plan P) (T : Team P) (a : ℝ), 0 < a →
    Match (F.law v) (F.law (v+Pi.single T a))
      (fun x y => ∃ i : ↥T.val, y = x + Pi.single i.val a)

def StartsZero (F : Rule P) := F.law 0 = Measure.dirac 0

omit [DecidableEq P] in
lemma Match.bound {μ ν : Measure (Pay P)} {R : Pay P → Pay P → Prop} (h : Match μ ν R)
    {A B : Set (Pay P)} (ha : A.Finite) (hb : B.Finite)
    (hr : ∀ x y, R x y → x ∈ A → y ∈ B) : μ A ≤ ν B := by
  obtain ⟨Ω,inst,m,X,Y,hX,hY,rfl,rfl,he⟩ := h
  rw [Measure.map_apply hX ha.measurableSet,Measure.map_apply hY hb.measurableSet]
  apply measure_mono_ae
  filter_upwards [he] with z hz using hr _ _ hz

omit [Fintype P] [DecidableEq P] in
lemma Match.flip {μ ν : Measure (Pay P)} {R : Pay P → Pay P → Prop} (h : Match μ ν R) :
    Match ν μ (fun x y => R y x) := by
  obtain ⟨Ω,inst,m,X,Y,hX,hY,rfl,rfl,he⟩ := h
  exact ⟨Ω,inst,m,Y,X,hY,hX,rfl,rfl,he⟩

lemma step {F : Rule P} (h : Local F) (v : Plan P) (T : Team P) (a : ℝ)
    {A B : Set (Pay P)} (ha : A.Finite) (hb : B.Finite)
    (ok : ∀ x ∈ A, ∀ i : ↥T.val, x + Pi.single i.val a ∈ B) :
    F.law v A ≤ F.law (v + Pi.single T a) B := by
  rcases lt_trichotomy 0 a with pos|rfl|neg
  · apply (h v T a pos).bound ha hb
    rintro x _ ⟨i,rfl⟩ hx
    exact ok _ hx i
  · simp
    apply measure_mono
    intro x hx
    simpa using ok x hx ⟨T.property.choose,T.property.choose_spec⟩
  · have z := (h (v + Pi.single T a) T (-a) (neg_pos.mpr neg)).flip
    rw [Pi.single_neg,add_neg_cancel_right] at z
    apply z.bound ha hb
    rintro _ y ⟨i,rfl⟩ hx
    simpa [Pi.single_neg] using ok _ hx i


/-- All ways to use the increments on a specified list of coordinates once. -/
def reach (A : Set (Pay P)) (d : Plan P) (s : Finset (Team P)) : Set (Pay P) :=
  Set.image2 (fun x (σ : Selector P) => x + ∑ T ∈ s, Pi.single (σ T).val (d T)) A Set.univ

lemma reach_finite {A : Set (Pay P)} (ha : A.Finite) (d : Plan P) (s : Finset (Team P)) :
    (reach A d s).Finite := ha.image2 _ (Set.finite_univ)

omit [Fintype P] in
lemma advance {A : Set (Pay P)} {d : Plan P} {s : Finset (Team P)}
    {T : Team P} (h : T ∉ s) (x : Pay P) (hx : x ∈ reach A d s) (i : ↥T.val) :
    x + Pi.single i.val (d T) ∈ reach A d (insert T s) := by
  obtain ⟨z,hz,σ,_,rfl⟩ := hx
  refine ⟨z,hz,Function.update σ T i,Set.mem_univ _,?_⟩
  dsimp only
  rw [sum_insert h,Function.update_self]
  have e : (∑ U ∈ s, (Pi.single (Function.update σ T i U).val (d U) : Pay P)) =
      ∑ U ∈ s, Pi.single (σ U).val (d U) := by
    apply sum_congr rfl
    intro U hu
    rw [Function.update_of_ne (show U ≠ T from fun e => h (e ▸ hu))]
  rw [e,add_comm (Pi.single i.val (d T) : Pay P),add_assoc]

lemma walk {F : Rule P} (h : Local F) (v d : Plan P) {A : Set (Pay P)} (ha : A.Finite)
    (s : Finset (Team P)) :
    F.law v A ≤ F.law (v + ∑ T ∈ s, Pi.single T (d T)) (reach A d s) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,add_zero]
    apply measure_mono
    intro x hx
    obtain ⟨σ⟩ : Nonempty (Selector P) := inferInstance
    exact ⟨x,hx,σ,Set.mem_univ _,by simp⟩
  | @insert T s ht ih =>
    rw [sum_insert ht,add_comm (Pi.single T (d T) : Plan P),←add_assoc]
    exact ih.trans (step h _ T (d T) (reach_finite ha _ _) (reach_finite ha _ _) (advance ht))

lemma walk_all {F : Rule P} (h : Local F) (u v : Plan P)
    {A : Set (Pay P)} (ha : A.Finite) :
    F.law u A ≤ F.law v (reach A (v-u) univ) := by
  have e : (∑ T, (Pi.single T ((v-u) T) : Plan P)) = v-u := by
    funext T
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [e,add_sub_cancel] using walk h u (v-u) ha univ

/-- Local comparisons imply finite support even for unrestricted Borel laws. -/
lemma supported {F : Rule P} (h : Local F) (hz : StartsZero F) (v : Plan P) :
    F.law v (Set.range (award v))ᶜ = 0 := by
  have e := walk_all h 0 v (Set.finite_singleton (0 : Pay P))
  rw [show F.law 0 = Measure.dirac 0 from hz,Measure.dirac_apply_of_mem (by simp),
      sub_zero] at e
  have sup : reach {0} v univ ⊆ Set.range (award v) := by
    rintro _ ⟨x,hx,σ,_,rfl⟩
    dsimp only
    rw [Set.mem_singleton_iff.mp hx,zero_add]
    exact ⟨σ,rfl⟩
  rw [prob_compl_eq_one_sub (Set.finite_range (award v)).measurableSet]
  exact tsub_eq_zero_of_le (e.trans (measure_mono sup))

lemma transfer {F : Rule P} (h : Local F) (hz : StartsZero F) (u v : Plan P)
    (A B : Set (Pay P))
    (ok : ∀ σ τ ρ, award u σ ∈ A → award u σ + award (v-u) τ = award v ρ → award v ρ ∈ B) :
    F.law u A ≤ F.law v B := by
  have ha := (Set.finite_range (award u)).inter_of_right A
  rw [←measure_inter_conull (s:=A) (supported h hz u)]
  apply (walk_all h u v ha).trans
  rw [←measure_inter_conull (s:=reach _ _ _) (supported h hz v)]
  apply measure_mono
  rintro _ ⟨⟨x,⟨hx,σ,rfl⟩,τ,_,rfl⟩,ρ,e⟩
  rw [←e]
  exact ok σ τ ρ hx e.symm


/- Instead of large binary dividends, the following proof avoids finitely
many proper affine equations. This also separates two targets at once. -/
section Avoid
variable {J K : Type} [DecidableEq J]

lemma avoid (a : K → (J → ℝ) → ℝ) (b : K → J → ℝ)
    (aff : ∀ k x j t, a k (x + Pi.single j t) = a k x + b k j * t)
    (s : Finset K) (good : ∀ k ∈ s, ∃ j, b k j ≠ 0) :
    ∃ x, ∀ k ∈ s, a k x ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert k s _ ih =>
    obtain ⟨x,hx⟩ := ih (fun i hi => good i (mem_insert_of_mem hi))
    obtain ⟨j,hj⟩ := good k (mem_insert_self ..)
    obtain ⟨t,ht⟩ := ((insert k s).image (fun i => -a i x / b i j)).exists_notMem
    refine ⟨x+Pi.single j t,?_⟩
    intro i hi eq
    rw [aff] at eq
    by_cases e : b i j = 0
    · have ni : i ≠ k := fun h => hj (h ▸ e)
      exact hx _ ((mem_insert.mp hi).resolve_left ni) (by simpa [e] using eq)
    · apply ht
      apply mem_image.mpr
      exact ⟨i,hi,(div_eq_iff e).mpr (by linarith)⟩
end Avoid

def Code (z v : Plan P) : Prop :=
  ∀ σ τ ρ, award z σ + award (v-z) τ = award v ρ → σ = τ

private abbrev Index (P : Type) := Plan P × Selector P × Selector P × Selector P × Team P

private def diff : Index P → Plan P → ℝ
  | (v,σ,τ,ρ,T), z =>
    (award z σ + award (v-z) τ - award v ρ) (σ T).val

private def slope : Index P → Team P → ℝ
  | (_,σ,τ,_,T), U =>
    (Pi.single (σ U).val 1 - Pi.single (τ U).val 1 : Pay P) (σ T).val

private lemma lin (k : Index P) (z : Plan P) (U : Team P) (t : ℝ) :
    diff k (z + Pi.single U t) = diff k z + slope k U*t := by
  rcases k with ⟨v,σ,τ,ρ,T⟩
  simp only [diff,slope,award_sub,award_add,award_single,Pi.sub_apply,Pi.add_apply,
    Pi.single_apply]
  split_ifs <;> ring

theorem separating (s : Finset (Plan P)) : ∃ z, ∀ v ∈ s, Code z v := by
  let constraints : Finset (Index P) :=
    (s ×ˢ (univ ×ˢ (univ ×ˢ (univ ×ˢ univ)))).filter
      (fun k => k.2.1 k.2.2.2.2 ≠ k.2.2.1 k.2.2.2.2)
  have good : ∀ k ∈ constraints, ∃ j, slope k j ≠ 0 := by
    rintro ⟨v,σ,τ,ρ,T⟩ hk
    have hne : (σ T).val ≠ (τ T).val := fun h => (mem_filter.mp hk).2 (Subtype.ext h)
    exact ⟨T,by simp [slope,hne]⟩
  obtain ⟨z,hz⟩ := avoid diff slope lin constraints good
  refine ⟨z,?_⟩
  intro v hv σ τ ρ eq
  funext T
  by_contra ne
  have hm : (v,σ,τ,ρ,T) ∈ constraints := by simp [constraints,hv,ne]
  exact hz _ hm (by simp [diff,eq])

lemma Code.injective {z v : Plan P} (h : Code z v) : Function.Injective (award z) := by
  intro σ τ e
  exact h σ τ τ (by rw [e,award_sub,add_sub_cancel])

lemma code_law {F : Rule P} (h : Local F) (hz : StartsZero F)
    {z v : Plan P} (hc : Code z v) (E : Set (Pay P)) :
    F.law v E = F.law z (award z '' (award v ⁻¹' E)) := by
  apply le_antisymm
  · apply transfer h hz
    intro σ τ ρ hs e
    have f : award z ρ + award (v-z) τ = award v σ := by
      rw [←e,award_sub,award_sub,add_assoc,sub_add_sub_cancel,sub_self,add_zero]
    have g := hc ρ τ σ f
    subst ρ
    exact ⟨τ,show award v τ ∈ E by rwa [←f,award_sub,add_sub_cancel] at hs,rfl⟩
  · apply transfer h hz
    intro σ τ ρ hs e
    obtain ⟨σ',hs',eq⟩ := hs
    have g := hc σ τ ρ e
    have g' := hc.injective eq
    subst σ'
    subst τ
    rw [award_sub,add_sub_cancel] at e
    rw [←e]
    exact hs'


/-- Probability weights on selectors, with the same weights in every game. -/
def Represents (F : Rule P) (p : Selector P → ℝ≥0∞) : Prop :=
  ∀ (v : Plan P) (E : Set (Pay P)),
    F.law v E = ∑ σ : Selector P, if award v σ ∈ E then p σ else 0

lemma Represents.total {F : Rule P} {p : Selector P → ℝ≥0∞} (hp : Represents F p) :
    ∑ σ, p σ = 1 := by simpa using (hp 0 Set.univ).symm

omit [DecidableEq P] in
lemma image_sum {X : Type} [Fintype X] {f : X → Pay P}
    (hf : Function.Injective f) (μ : Measure (Pay P)) (s : Set X) :
    μ (f '' s) = ∑ x, if x ∈ s then μ {f x} else 0 := by
  let t := Finset.univ.filter (fun x => x ∈ s)
  have e : f '' s = ⋃ x ∈ t, ({f x} : Set (Pay P)) := by ext; simp [t,Set.mem_image,eq_comm]
  have hd : (↑t : Set X).PairwiseDisjoint (fun x => ({f x} : Set (Pay P))) := by
    intro i _ j _ ne
    exact Set.disjoint_singleton.mpr (hf.ne ne)
  rw [e,measure_biUnion_finset hd (fun _ _ => measurableSet_singleton _)]
  exact sum_filter _ _

theorem represent {F : Rule P} (h : Local F) (hz : StartsZero F) :
    ∃! p, Represents F p := by
  obtain ⟨c,hc⟩ := separating ({0} : Finset (Plan P))
  have inj := (hc 0 (by simp)).injective
  let p := fun σ => F.law c {award c σ}
  refine ⟨p,?_,?_⟩
  · intro v E
    obtain ⟨z,hz'⟩ := separating {c,v}
    have a := code_law h hz (hz' c (by simp)) (award c '' (award v ⁻¹' E))
    rw [Set.preimage_image_eq _ inj] at a
    rw [code_law h hz (hz' v (by simp)),←a,image_sum inj]
    simp only [Set.mem_preimage,p]
  · intro q hq
    funext σ
    have e := hq c {award c σ}
    simp only [Set.mem_singleton_iff,inj.eq_iff,sum_ite_eq',mem_univ,ite_true] at e
    exact e.symm



/-- Draw from any finite list of weights and return its labeled payout. -/
def mix {X : Type} [Fintype X] (p : X → ℝ≥0∞) (a : X → Pay P) : Measure (Pay P) :=
  ∑ x, p x • Measure.dirac (a x)

omit [DecidableEq P] in
lemma mix_apply {X : Type} [Fintype X] (p : X → ℝ≥0∞) (a : X → Pay P) (E : Set (Pay P)) :
    mix p a E = ∑ x, if a x ∈ E then p x else 0 := by
  simp only [mix,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply]
  apply Finset.sum_congr rfl
  intro x _
  by_cases e : a x ∈ E <;> simp [e]

omit [DecidableEq P] in
lemma match_mix {X : Type} [Fintype X] (p : X → ℝ≥0∞) (a b : X → Pay P)
    (R : Pay P → Pay P → Prop) (ok : ∀ x, R (a x) (b x)) :
    Match (mix p a) (mix p b) R := by
  let mX : MeasurableSpace X := ⊤
  have ma : Measurable a := fun _ _ => trivial
  have mb : Measurable b := fun _ _ => trivial
  let μ : Measure X := ∑ x, p x • Measure.dirac x
  have e (f : X → Pay P) (hf : Measurable f) : μ.map f = mix p f := by
    ext E hE
    rw [Measure.map_apply hf hE,mix_apply]
    have inst : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
    simp only [μ,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : f x ∈ E <;> simp [Set.indicator, hx]
  exact ⟨X,mX,μ,a,b,ma,mb,e a ma,e b mb,Filter.Eventually.of_forall ok⟩

lemma Represents.mix_eq {F : Rule P} {p : Selector P → ℝ≥0∞} (hp : Represents F p)
    (v : Plan P) : F.law v = mix p (award v) := by
  ext E _
  rw [mix_apply,hp v]

theorem Represents.local_zero {F : Rule P} {p : Selector P → ℝ≥0∞} (hp : Represents F p) :
    Local F ∧ StartsZero F := by
  constructor
  · intro v T a _
    rw [hp.mix_eq,hp.mix_eq]
    apply match_mix
    intro σ
    exact ⟨σ T,by rw [award_add,award_single]⟩
  · unfold StartsZero
    ext E _
    rw [hp 0 E,Measure.dirac_apply]
    by_cases e : (0 : Pay P) ∈ E <;> simp [e,hp.total]

theorem representation_iff (F : Rule P) :
    Local F ∧ StartsZero F ↔ ∃! p, Represents F p :=
  ⟨fun h => represent h.1 h.2,fun ⟨_,h,_⟩ => h.local_zero⟩

#print axioms representation_iff
end Bonus
