module
public import Shapley.Identification.Four
public import Shapley.Identification.Moments
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.UniformSpace.Pi
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
open Set Filter Topology
open scoped Classical Uniformity
noncomputable section
namespace Identification.Four

/-!
# Loss of uniform inverse continuity

A test is a labeled partition and a continuous real function of its
payout vector. The product uniformity is that of simultaneous approximate
agreement on any finite collection of tests. We even allow unbounded
continuous functions, since each of our observations has finite support.
-/

def leftW : Weights := fun i => if i = 2 then 0 else 1
def rightW : Weights := fun i => if i = 0 then 1 else if i = 1 then -1 else 0

lemma w_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem common : SameLaw (game leftW 0) (game rightW 0) := by
  apply same
  intro i
  rcases w_cases i with rfl|rfl|rfl <;> norm_num [leftW,rightW]

lemma bound {t : ℝ} (p : 0 < t) (q : t ≤ 1) (A : Side) :
    |residual leftW A + bump t A| ≤ 1 ∧ |residual rightW A + bump t A| ≤ 1 := by
  by_cases h : ∃ i, key A = team i
  · obtain ⟨i,h⟩ := h
    rw [via leftW h,via rightW h]
    simp only [bump,h,ite_eq_right (small i).symm,add_zero]
    rcases w_cases i with rfl|rfl|rfl <;> norm_num [leftW,rightW]
  simp only [residual,dite_eq_right h,zero_add,bump,and_self]
  split
  · rwa [abs_of_pos p]
  · norm_num

theorem distance {t : ℝ} (p : 0 < t) (q : t ≤ 1) :
    dist (game leftW t) (game rightW t) = 2 ∧
    dist (game leftW t) (dual (game rightW t)) = 2 := by
  have est (A : Side) := And.intro (abs_le.mp (bound p q A).1) (abs_le.mp (bound p q A).2)
  constructor <;> rw [dist_pi_eq_iff (by norm_num : (0:ℝ) < 2)]
  · refine ⟨⟨team 1,?_⟩,?_⟩
    · norm_num [Real.dist_eq,on_team,leftW,rightW]
    intro A
    rw [Real.dist_eq,game,game,abs_le]
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := est A
    constructor <;> linarith
  refine ⟨⟨team 0,?_⟩,?_⟩
  · rw [Real.dist_eq,on_team,dual_formula,via _ (key_team 0),size,bump_team]
    norm_num [leftW,rightW]
  intro A
  rw [Real.dist_eq,game,dual_formula,abs_le]
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := est A
  constructor <;> linarith

structure Test where
  l : Blocks Player
  valid : Partition l
  F : Game Player → ℝ
  cont : Continuous F

abbrev Data := Test → ℝ

def data (v : Game Player) : Data := fun a => average v a.l a.F

lemma path (c : Weights) (A : Side) : Continuous fun t => game c t A := by
  simp only [game,bump]
  by_cases h : key A = {0}
  · simp only [ite_eq_left h]
    exact continuous_const.add continuous_id
  · simp only [ite_eq_right h]
    exact continuous_const

lemma test_continuous (c : Weights) (a : Test) :
    Continuous fun t => data (game c t) a := by
  have e (l : Blocks Player) : Continuous fun t => payout (game c t) l := by
    apply continuous_pi
    intro B
    exact (path c _).sub (path c _)
  have s (L : List (Blocks Player)) :
      Continuous fun t => (L.map fun l => a.F (payout (game c t) l)).sum := by
    induction L with
    | nil => simpa only [List.map_nil,List.sum_nil] using
        (continuous_const : Continuous fun _ : ℝ => (0:ℝ))
    | cons l L ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (a.cont.comp (e l)).add ih
  simp only [data,average,observe,div_eq_mul_inv]
  exact (s _).mul continuous_const

theorem converges (c : Weights) :
    Tendsto (fun t => data (game c t)) (𝓝[>] 0) (𝓝 (data (game c 0))) :=
  (show Continuous (fun t => data (game c t)) from
    continuous_pi (test_continuous c)).continuousAt.continuousWithinAt

lemma same_limit : data (game leftW 0) = data (game rightW 0) := by
  funext a
  simp only [data,average,common a.l a.valid a.F]

theorem collision :
    Tendsto (fun t => (data (game leftW t),data (game rightW t))) (𝓝[>] 0) (𝓤 Data) := by
  have h := converges leftW
  rw [same_limit] at h
  exact (h.prodMk_nhds (converges rightW)).mono_right (nhds_le_uniformity _)

/-- Each of the two games is individually identifiable up to duality. -/
def Identifiable (v : Game Player) : Prop :=
  v ∅ = 0 ∧ d v {0} ≠ 0 ∧
  ∀ w : Game Player, w ∅ = 0 → (SameLaw v w ↔ w = v ∨ w = dual v)

lemma identified (c : Weights) {t : ℝ} (p : 0 < t) : Identifiable (game c t) :=
  ⟨zero _ _,anchor _ p,fun _ hw => singleton (zero _ _) hw _ (anchor _ p)⟩

/-- Even testing all continuous functions of every grouped payout cannot
yield a uniform reconstruction rule on games with an active singleton. -/
theorem nonuniform (U : Set (Data × Data)) (hU : U ∈ 𝓤 Data) :
    ∃ v w, Identifiable v ∧ Identifiable w ∧ (data v,data w) ∈ U ∧
      dist v w = 2 ∧ dist v (dual w) = 2 := by
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, (data (game leftW t),data (game rightW t)) ∈ U :=
    collision.eventually (eventually_mem_set.mpr hU)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,⟨p,q⟩,n⟩ := ((pos.and small).and near).exists
  exact ⟨_,_,identified leftW p,identified rightW p,n,distance p q.le⟩

#print axioms distance
#print axioms collision
#print axioms nonuniform
end Identification.Four
