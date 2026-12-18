module
public import Shapley.Identification.Reversal
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card

@[expose] public section
open Set
open scoped Classical
noncomputable section
namespace Identification.Four

/-!
# The complete four-player example

Index the three opposite pairs by the partner of player zero.
The extra singleton term is used for the limiting example.
-/

abbrev Player := Fin 4
abbrev Side := Set Player
abbrev Weights := Fin 3 → ℝ
abbrev Signs := Fin 3 → Bool

def key (A : Side) : Side := if 0 ∈ A then A else Aᶜ
def team (i : Fin 3) : Side := {0,i.succ}

lemma key_compl (A : Side) : key Aᶜ = key A := by
  by_cases h : 0 ∈ A <;> simp [key,h]

lemma key_team (i : Fin 3) : key (team i) = team i := by simp [key,team]

lemma team_inj : Function.Injective team := by
  intro i j e
  have h : i.succ ∈ team j := by rw [←e]; simp [team]
  simpa [team] using h

lemma size (i : Fin 3) : (team i).toFinset.card = 2 := by
  have e : (team i).toFinset = ({0,i.succ} : Finset Player) := by
    ext j
    rw [Set.mem_toFinset]
    simp [team]
  rw [e]
  simp [(Fin.succ_ne_zero i).symm]

lemma small (i : Fin 3) : ({0} : Side) ≠ team i := by
  intro h
  have z := size i
  rw [←h] at z
  simp at z

lemma key_size {A : Side} {i : Fin 3} (h : key A = team i) : A.toFinset.card = 2 := by
  have a := size i
  rw [←h] at a
  unfold key at a
  split at a
  · exact a
  rw [Set.toFinset_compl] at a
  have b := Finset.card_add_card_compl A.toFinset
  rw [Fintype.card_fin] at b
  omega

def residual (c : Weights) (A : Side) : ℝ :=
  if h : ∃ i, key A = team i then c h.choose else 0

lemma via (c : Weights) {A : Side} {i : Fin 3} (h : key A = team i) :
    residual c A = c i := by
  have ex : ∃ j, key A = team j := ⟨i,h⟩
  rw [residual,dite_eq_left ex,team_inj (ex.choose_spec.symm.trans h)]

lemma off (c : Weights) {A : Side} (h : A.toFinset.card ≠ 2) : residual c A = 0 :=
  dite_eq_right (by rintro ⟨i,e⟩; exact h (key_size e))

lemma comp (c : Weights) (A : Side) : residual c Aᶜ = residual c A := by
  simp only [residual,key_compl]

def bump (t : ℝ) (A : Side) : ℝ := if key A = {0} then t else 0

lemma bump_team (t : ℝ) (i : Fin 3) : bump t (team i) = 0 := by
  simp [bump,key_team,(small i).symm]

lemma bump_compl (t : ℝ) (A : Side) : bump t Aᶜ = bump t A := by simp [bump,key_compl]

def game (c : Weights) (t : ℝ) : Game Player := fun A =>
  2 * (A.toFinset.card:ℝ) + residual c A + bump t A

lemma zero (c : Weights) (t : ℝ) : game c t ∅ = 0 := by
  have h : residual c ∅ = 0 := off c (by simp)
  simp [game,h,bump,key,(singleton_ne_univ (0 : Player)).symm]

lemma total (c : Weights) (t : ℝ) : game c t univ = 8 := by
  have h : residual c univ = 0 := off c (by simp [Player])
  norm_num [game,h,bump,key,(singleton_ne_univ (0 : Player)).symm,Player]

lemma count (A : Side) : (A.toFinset.card:ℝ) + Aᶜ.toFinset.card = 4 := by
  rw [Set.toFinset_compl]
  have e := Finset.card_add_card_compl A.toFinset
  rw [Fintype.card_fin] at e
  exact_mod_cast e

lemma twice (c : Weights) (t : ℝ) (A : Side) :
    d (game c t) A = 2 * (residual c A + bump t A) := by
  rw [d,total]
  unfold game
  rw [comp,bump_compl]
  have h := count A
  rw [Set.toFinset_compl] at h ⊢
  linarith

lemma anchor (c : Weights) {t : ℝ} (ht : 0 < t) : d (game c t) {0} ≠ 0 := by
  rw [twice,off c (by simp)]
  simp [bump,key,ht.ne']

lemma on_team (c : Weights) (t : ℝ) (i : Fin 3) :
    game c t (team i) = 4 + c i := by
  rw [game,size,via c (key_team i),bump_team]
  norm_num

lemma dual_formula (c : Weights) (t : ℝ) (A : Side) :
    dual (game c t) A = 2 * (A.toFinset.card:ℝ) - residual c A - bump t A := by
  rw [dual,total,game,comp,bump_compl]
  have h := count A
  rw [Set.toFinset_compl] at h ⊢
  linarith

lemma same {c e : Weights} (h : ∀ i, c i ^ 2 = e i ^ 2) :
    SameLaw (game c 0) (game e 0) := by
  apply DataAgree.sufficient
  refine ⟨by rw [total,total],?_,?_⟩
  · intro A
    simp only [game,comp,bump_compl]
    ring
  intro A B ab
  simp only [twice,bump,ite_self,add_zero]
  by_cases a : A.toFinset.card = 2
  · by_cases b : B.toFinset.card = 2
    · have eq : A = B := Set.toFinset_inj.mp (Finset.eq_of_subset_of_card_le
        (Set.toFinset_subset_toFinset.mpr ab) (by omega))
      subst B
      by_cases u : ∃ i, key A = team i
      · obtain ⟨i,u⟩ := u
        rw [via c u,via e u]
        nlinarith [h i]
      simp [residual,u]
    simp [off c b,off e b]
  simp [off c a,off e a]

def weights (b : Signs) : Weights := fun i => if b i then 1 else -1
def member (b : Signs) := game (weights b) 0

theorem indistinguishable (b b' : Signs) : SameLaw (member b) (member b') := by
  apply same
  intro i
  simp only [weights]
  split_ifs <;> norm_num

lemma inj : Function.Injective member := by
  intro b b' e
  funext i
  have a := congrFun e (team i)
  simp only [member,on_team,weights,add_right_inj] at a
  cases he : b i <;> cases hf : b' i
  · rfl
  · norm_num [he,hf] at a
  · norm_num [he,hf] at a
  · rfl

lemma bounded (b : Signs) (A : Side) :
    -1 ≤ residual (weights b) A ∧ residual (weights b) A ≤ 1 := by
  unfold residual weights
  split_ifs <;> norm_num

theorem increasing (b : Signs) : StrictMono (member b) := by
  intro A B lt
  have h := Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr lt)
  have e : (A.toFinset.card:ℝ)+1 ≤ B.toFinset.card := by exact_mod_cast h
  simp only [member,game,bump,ite_self,add_zero]
  by_cases a : A.toFinset.card = 2
  · rw [off (weights b) (by omega : B.toFinset.card ≠ 2)]
    linarith [(bounded b A).2]
  rw [off (weights b) a]
  linarith [(bounded b B).1]

theorem core (b : Signs) : HasCore (member b) ↔ ∀ i, b i = false := by
  constructor
  · intro ok i
    have h : d (game (weights b) 0) (team i) ≤ 0 := sub_nonpos.mpr (demand ok _)
    rw [twice,via _ (key_team i),bump_team] at h
    by_contra ne
    have e : b i = true := Bool.eq_true_of_not_eq_false ne
    norm_num [weights,e] at h
  · intro neg
    refine ⟨fun _ => 2,?_,?_⟩
    · rw [member,total]
      norm_num [Player]
    intro A
    have f : (Finset.univ.filter fun i => i ∈ A) = A.toFinset := by ext; simp
    have r : residual (weights b) A ≤ 0 := by
      unfold residual
      split <;> simp [weights,neg]
    rw [←Finset.sum_filter,f,Finset.sum_const,nsmul_eq_mul]
    simp only [member,game,bump,ite_self,add_zero]
    linarith

/-- The eight games exhaust the observational class, including among
games with no monotonicity or core assumptions. -/
theorem complete (b : Signs) {w : Game Player} (hw : w ∅ = 0) :
    SameLaw (member b) w ↔ ∃! a, member a = w := by
  constructor
  · intro law
    let a : Signs := fun i => decide (0 < d w (team i))
    have m := (classification (zero _ _) hw).mp law
    have p := (classification (zero _ _) hw).mp
      (show SameLaw (member a) w by
        intro l hl F
        exact (indistinguishable a b l hl F).trans (law l hl F))
    have team_value (i : Fin 3) : d w (team i) = 2 * weights a i := by
      have u := square_d m (team i)
      rw [twice,via _ (key_team i),bump_team] at u
      have z : d w (team i) ^ 2 = 2 ^ 2 := by
        rw [←u]
        unfold weights
        split <;> norm_num
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp z with e|e <;>
        norm_num [a,weights,e]
    have result : member a = w := by
      funext A
      apply (equal_d p A).mpr
      by_cases ex : ∃ i, key A = team i
      · obtain ⟨i,h⟩ := ex
        have eq (x : Game Player) : d x A = d x (team i) := by
          rw [←h]
          unfold key
          split <;> simp [dc]
        rw [eq,eq w,twice,via _ (key_team i),bump_team,add_zero,team_value]
      have z := square_d p A
      simp [twice,residual,ex,bump] at z ⊢
      exact (sq_eq_zero_iff.mp z.symm).symm
    exact ⟨a,result,fun _ e => inj (e.trans result.symm)⟩
  · rintro ⟨a,rfl,_⟩
    exact indistinguishable b a

theorem eight (b : Signs) : Nat.card (Fiber (member b)) = 8 := by
  let f : Signs → Fiber (member b) := fun a =>
    ⟨member a,zero _ _,indistinguishable b a⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ h => inj (congrArg Subtype.val h),?_⟩
    rintro ⟨w,hw,law⟩
    obtain ⟨a,rfl,_⟩ := (complete b hw).mp law
    exact ⟨a,rfl⟩
  rw [←Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card]
  simp [Signs]

#print axioms indistinguishable
#print axioms increasing
#print axioms core
#print axioms complete
#print axioms eight
end Identification.Four
