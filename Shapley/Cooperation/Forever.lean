module
public import Shapley.Cooperation.Streams

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace BorelCompetition.Streams

/-!
# Prescriptions versus cooperation with probability one

The law concerns one path and a countable conjunction of events. All
incentive constraints are still checked from every finite history.
-/

variable {s : Menu} (X : Row s) (Y : Column s)

def Forever : Prop := ∀ᵐ ω ∂law X Y [], ∀ n : ℕ, ω (n+1) = (false,L s)

lemma constant_iff {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure A) [IsProbabilityMeasure μ] (a : A) :
    (∀ᵐ x ∂μ, x = a) ↔ μ = Measure.dirac a := by
  constructor
  · intro h
    have c : id =ᵐ[μ] fun _ => a := h
    simpa [Measure.map_const] using Measure.map_congr c
  rintro rfl
  simp

lemma from_record (n : ℕ) :
    (∀ᵐ ω ∂law X Y [], ω (n+1) = (false,L s)) ↔
    ∀ᵐ ω ∂law X Y [], ∀ᵐ a ∂moves X Y [] n (takePlay s n ω), a = (false,L s) := by
  let p := fun z : Prefix s n × Pair s => z.2 = (false,L s)
  let f := fun ω : Play s => (takePlay s n ω,ω (n+1))
  have mf : Measurable f := (measurable_takePlay s n).prodMk (measurable_pi_apply _)
  have m : MeasurableSet {z | p z} := measurableSet_eq_fun measurable_snd measurable_const
  have ma : MeasurableSet {a : Pair s | a ≠ (false,L s)} :=
    (measurableSet_singleton _).compl
  have mb : MeasurableSet {t | ∀ᵐ a ∂moves X Y [] n t, a = (false,L s)} := by
    simp only [ae_iff]
    exact measurableSet_eq_fun ((moves X Y [] n).measurable_coe ma) measurable_const
  change (∀ᵐ ω ∂law X Y [], p (f ω)) ↔ _
  rw [←ae_map_iff mf.aemeasurable m]
  unfold f
  rw [step_law,Measure.ae_compProd_iff m]
  exact ae_map_iff (measurable_takePlay s n).aemeasurable mb

lemma pair_iff (l : Hist s) :
    (∀ᵐ z ∂(X.law l).prod (Y.law l), z = (false,L s)) ↔
    X.law l = Measure.dirac false ∧ Y.law l = Measure.dirac (L s) := by
  rw [constant_iff]
  constructor
  · intro e
    have a := congrArg (Measure.map Prod.fst) e
    have b := congrArg (Measure.map Prod.snd) e
    rw [Measure.map_fst_prod,Measure.map_dirac] at a
    rw [Measure.map_snd_prod,Measure.map_dirac] at b
    simpa only [measure_univ,one_smul] using And.intro a b
  rintro ⟨a,b⟩
  rw [a,b,Measure.dirac_prod_dirac]

lemma next_iff (n : ℕ) (hist : ∀ᵐ ω ∂law X Y [], past [] n ω = path s n) :
    (∀ᵐ ω ∂law X Y [], ω (n+1) = (false,L s)) ↔
    X.law (path s n) = Measure.dirac false ∧ Y.law (path s n) = Measure.dirac (L s) := by
  rw [from_record,←pair_iff]
  constructor
  · intro act
    obtain ⟨ω,hh,h⟩ := (hist.and act).exists
    rw [moves_eq] at h
    rw [←hh]
    exact h
  intro h
  filter_upwards [hist] with ω hh
  rw [moves_eq]
  rw [←hh] at h
  exact h

theorem forever_iff : Forever X Y ↔ OnPath X Y := by
  constructor
  · intro a
    have history (n : ℕ) : ∀ᵐ ω ∂law X Y [], past [] n ω = path s n := by
      induction n with
      | zero => exact Eventually.of_forall fun _ => rfl
      | succ n ih =>
        filter_upwards [ih,a] with ω e h
        rw [past_step,h n,e,path]
    exact fun n => (next_iff X Y n (history n)).mp (ae_all_iff.mp a n)
  intro a
  have history (n : ℕ) : ∀ᵐ ω ∂law X Y [], past [] n ω = path s n := by
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [ih,(next_iff X Y n ih).mpr (a n)] with ω e p
      rw [past_step,p,e,path]
  exact ae_all_iff.mpr fun n => (next_iff X Y n (history n)).mpr (a n)

#print axioms forever_iff
end BorelCompetition.Streams
