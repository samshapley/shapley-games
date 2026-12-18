module
public import Shapley.Bonus.Gluing
public import Shapley.Bonus.Markers

@[expose] public section
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace Bonus.Stability

/-!
# A common draw for all comparisons to an auxiliary game

Compose matchings in either direction along a coordinate path.
The terminal relation records a selector of all the recipients.
Then extend one draw at the auxiliary game by finitely many such paths.
-/

variable {P : Type} [Fintype P] [DecidableEq P] {F : Rule P} {ε : ℝ≥0∞}

def Given {J : Type} (a : J → Pay P) (x y : Pay P) : Prop :=
  ∃ j, y = x + a j

omit [DecidableEq P] in
lemma observable_given {J : Type} [Countable J] (a : J → Pay P) : Observable (Given a) := by
  have e : {p : Pay P × Pay P | Given a p.1 p.2} =
      ⋃ j : J, {p : Pay P × Pay P | p.2 = p.1 + a j} := by
    ext p
    simp [Given]
  unfold Observable
  rw [e]
  exact MeasurableSet.iUnion fun j =>
    measurableSet_eq_fun measurable_snd (measurable_fst.add measurable_const)

def Single (T : Team P) (a : ℝ) := Given (fun i : ↥T.val => Pi.single i.val a)

def Path (d : Plan P) (s : Finset (Team P)) (x y : Pay P) := y ∈ reach {x} d s

omit [Fintype P] in
lemma path_iff {d : Plan P} {s : Finset (Team P)} {x y : Pay P} :
    Path d s x y ↔ ∃ σ : Selector P, y = x + ∑ T ∈ s, Pi.single (σ T).val (d T) := by
  constructor
  · rintro ⟨z,hz,σ,_,rfl⟩
    exact ⟨σ,by rw [Set.mem_singleton_iff.mp hz]⟩
  rintro ⟨σ,rfl⟩
  exact ⟨x,rfl,σ,Set.mem_univ _,rfl⟩

lemma observable_path (d : Plan P) (s : Finset (Team P)) : Observable (Path d s) := by
  have e : Path d s =
      Given (fun σ : Selector P => ∑ T ∈ s, Pi.single (σ T).val (d T)) := by
    funext x y
    exact propext path_iff
  rw [e]
  exact observable_given _

omit [Fintype P] [DecidableEq P] in
lemma diagonal (μ : Measure (Pay P)) (R : Pay P → Pay P → Prop) (ok : ∀ x, R x x)
    (ε : ℝ≥0∞) : ApproxMatch μ μ R ε := by
  refine ⟨Pay P,inferInstance,μ,id,id,measurable_id,measurable_id,
    Measure.map_id,Measure.map_id,?_⟩
  simp [ok]

lemma signed_step (h : LocalError F ε) (v : Plan P) (T : Team P) (a : ℝ) :
    ApproxMatch (F.law v) (F.law (v + Pi.single T a)) (Single T a) ε := by
  rcases lt_trichotomy 0 a with pos|rfl|neg
  · exact h v T a pos
  · rw [Pi.single_zero,add_zero]
    exact diagonal _ _ (fun x => ⟨⟨T.property.choose,T.property.choose_spec⟩,by simp⟩) _
  have m := (h (v + Pi.single T a) T (-a) (neg_pos.mpr neg)).flip
  rw [Pi.single_neg,add_neg_cancel_right] at m
  obtain ⟨Ω,inst,ρ,x,y,mx,my,l,r,b⟩ := m
  refine ⟨Ω,inst,ρ,x,y,mx,my,l,r,(measure_mono ?_).trans b⟩
  intro z bad e
  obtain ⟨i,g⟩ := e
  apply bad
  exact ⟨i,by simp [g,Pi.single_neg]⟩

theorem follow (h : LocalError F ε) (v d : Plan P) (s : Finset (Team P)) :
    ApproxMatch (F.law v) (F.law (v+∑ T ∈ s, Pi.single T (d T)))
      (Path d s) (s.card*ε) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,add_zero]
    apply diagonal
    intro x
    obtain ⟨σ⟩ : Nonempty (Selector P) := inferInstance
    exact path_iff.mpr ⟨σ,by simp⟩
  | @insert T s ht ih =>
    rw [sum_insert ht,add_comm (Pi.single T (d T) : Plan P),←add_assoc,
      card_insert_of_notMem ht,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    apply ih.glue (signed_step h _ T (d T)) (observable_path d s)
      (observable_given (fun i : ↥T.val => Pi.single i.val (d T)))
    rintro x y z hxy ⟨i,rfl⟩
    exact advance ht _ hxy i

theorem path_match (h : LocalError F ε) (v w : Plan P) :
    ApproxMatch (F.law v) (F.law w) (Path (w-v) univ) (cost P ε) := by
  have e : (∑ T, (Pi.single T ((w-v) T) : Plan P)) = w-v := by
    funext T
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [e,add_sub_cancel,card_univ,cost] using follow h v (w-v) univ

/-- All paths have the very same initial random variable. -/
theorem common (h : LocalError F ε) (z : Plan P) (s : Finset (Plan P)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (X : Ω → Pay P)
      (Y : Plan P → Ω → Pay P), IsProbabilityMeasure ρ ∧ Measurable X ∧
      ρ.map X = F.law z ∧ ∀ v ∈ s, Measurable (Y v) ∧ ρ.map (Y v) = F.law v ∧
        ρ {a | ¬ Path (v-z) univ (X a) (Y v a)} ≤ cost P ε := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Pay P,inferInstance,F.law z,id,fun _ => id,inferInstance,
      measurable_id,Measure.map_id,by simp⟩
  | @insert v s hv ih =>
    obtain ⟨Ω,inst,ρ,X,Y,prob,mx,l,good⟩ := ih
    obtain ⟨τ,p,old,new,ok⟩ :=
      (path_match h z v).extend (observable_path _ _) ρ X mx l
    let Z := fun u => if u = v then (Prod.snd : Ω × Pay P → Pay P) else Y u ∘ Prod.fst
    refine ⟨Ω × Pay P,inferInstance,τ,X ∘ Prod.fst,Z,p,mx.comp measurable_fst,?_,?_⟩
    · rw [←Measure.map_map mx measurable_fst,old,l]
    intro w hw
    rcases mem_insert.mp hw with rfl|hs'
    · simp only [Z,ite_true]
      exact ⟨measurable_snd,new,ok⟩
    have ne : w ≠ v := fun e => hv (e ▸ hs')
    obtain ⟨my,y,err⟩ := good w hs'
    simp only [Z,ite_eq_right ne]
    refine ⟨my.comp measurable_fst,by rw [←Measure.map_map my measurable_fst,old,y],?_⟩
    have bad : MeasurableSet {a | ¬ Path (w-z) univ (X a) (Y w a)} :=
      (MeasurableSet.preimage (observable_path _ _) (mx.prodMk my)).compl
    change τ (Prod.fst ⁻¹' {a | ¬ Path (w-z) univ (X a) (Y w a)}) ≤ _
    rw [←Measure.map_apply measurable_fst bad,old]
    exact err

#print axioms path_match
#print axioms common
end Bonus.Stability
