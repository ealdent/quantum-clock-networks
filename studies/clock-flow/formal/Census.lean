import ClockFlow.Order

/-! One collective cubic coefficient after the pair tests suffices.
The identity counts both orientations and all three starting points. -/
noncomputable section
namespace ClockFlow.Census
open Finset
variable {P : Type*} {S : Matrix P P ℝ}

structure Signs (S : Matrix P P ℝ) : Prop where
  diag : ∀ i, S i i = 0
  skew : ∀ i j, S i j = -S j i
  values : ∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1

def defect [DecidableEq P] (S : Matrix P P ℝ) (i j k : P) :=
  1 + S i j * S j k + S j k * S k i + S k i * S i j -
  if i = j ∧ j = k then 1 else 0

theorem triangle [DecidableEq P] (s : Signs S) (i j k : P) :
    defect S i j k = if (S i j = 1 ∧ S j k = 1 ∧ S k i = 1) ∨
      (S i j = -1 ∧ S j k = -1 ∧ S k i = -1) then 4 else 0 := by
  unfold defect
  by_cases a : i = j
  · subst j
    by_cases e : i = k
    · subst k; norm_num [s.diag]
    · rcases s.values i k e with h | h <;> rw [s.skew k i] <;> norm_num [s.diag,h,e]
  by_cases b : j = k
  · subst k
    rcases s.values i j a with h | h <;> rw [s.skew j i] <;> norm_num [s.diag,h,a]
  by_cases d : k = i
  · subst k
    rcases s.values i j a with h | h <;> rw [s.skew j i] <;> norm_num [s.diag,h,a]
  rcases s.values i j a with h | h <;> rcases s.values j k b with g | g <;>
    rcases s.values k i d with e | e <;> norm_num [h,g,e,a]

variable [Fintype P]

def bulk (S : Matrix P P ℝ) := ∑ i, (∑ j, S i j)^2

theorem count [DecidableEq P] (skew : ∀ i j, S i j = -S j i) :
    ∑ i, ∑ j, ∑ k, defect S i j k =
      (Fintype.card P : ℝ)^3 - Fintype.card P - 3 * bulk S := by
  have a : ∑ i, ∑ j, ∑ k, S i j * S j k = -bulk S := by
    rw [sum_comm]
    unfold bulk
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    simp only [← mul_sum, ← sum_mul]
    have e : ∑ i, S i j = -(∑ i, S j i) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => skew i j
    rw [e]
    ring
  have b : ∑ i, ∑ j, ∑ k, S j k * S k i = -bulk S := by
    rw [sum_comm]
    conv_lhs => arg 2; ext j; rw [sum_comm]
    exact a
  have d : ∑ i, ∑ j, ∑ k, S k i * S i j = -bulk S := by
    conv_lhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    exact a
  have z : (∑ i : P, ∑ j : P, ∑ k : P, if i = j ∧ j = k then (1:ℝ) else 0) =
      Fintype.card P := by simp [ite_and]
  simp only [defect, sum_sub_distrib, sum_add_distrib, a, b, d, z]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

theorem exact_iff [DecidableEq P] (s : Signs S) :
    3 * bulk S = (Fintype.card P : ℝ)^3 - Fintype.card P ↔
    ∀ i j k, S i j = 1 → S j k = 1 → S k i = 1 → False := by
  have pos (i j k : P) : 0 ≤ defect S i j k := by
    rw [triangle s]
    split <;> norm_num
  rw [eq_comm, ← sub_eq_zero, ← count s.skew]
  constructor
  · intro zero i j k a b d
    have hi := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => pos i j k)).mp zero i (mem_univ i)
    have hj := (sum_eq_zero_iff_of_nonneg
      (fun j _ => sum_nonneg fun k _ => pos i j k)).mp hi j (mem_univ j)
    have hk := (sum_eq_zero_iff_of_nonneg (fun k _ => pos i j k)).mp hj k (mem_univ k)
    norm_num [triangle s, a,b,d] at hk
  · intro hn
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro k _
    rw [triangle s]
    apply if_neg
    rintro (⟨a,b,d⟩ | ⟨a,b,d⟩)
    · exact hn i j k a b d
    · exact hn j i k (by rw [s.skew j i,a,neg_neg]) (by rw [s.skew i k,d,neg_neg])
        (by rw [s.skew k j,b,neg_neg])

/-- Convert the real signs back to the complex kernel used in the constraint. -/
theorem line_of_bulk [DecidableEq P] (s : Signs S) {c : ℂ} (nc : c ≠ 0)
    (h : 3 * bulk S = (Fintype.card P : ℝ)^3 - Fintype.card P) :
    ∃ l, Line (Matrix.of fun i j => (S i j : ℂ)*c) c l := by
  let B : Matrix P P ℂ := Matrix.of fun i j => (S i j : ℂ)*c
  have a : Scores B c := by
    refine ⟨nc,fun i => by simp [B,s.diag],?_,?_⟩
    · intro i j
      change (S i j : ℂ)*c = -((S j i : ℂ)*c)
      rw [s.skew i j]
      simp
    · intro i j e
      rcases s.values i j e with v | v
      · left; simp [B,v]
      · right; simp [B, s.skew j i,v]
  apply a.line
  intro i j k hij hjk hki
  have toSign : ∀ i j, B i j = c → S i j = 1 := by
    intro u v e
    have eq : (S u v : ℂ) * c = 1 * c := e.trans (one_mul _).symm
    exact_mod_cast mul_right_cancel₀ nc eq
  exact (exact_iff s).mp h i j k (toSign i j hij) (toSign j k hjk) (toSign k i hki)

end ClockFlow.Census
