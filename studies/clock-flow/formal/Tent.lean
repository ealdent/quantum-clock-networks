import ClockFlow.GoldenSeparation

/-! One odd, triangular pulse. Moving its edge changes the calibrated
image only on two short intervals, even for a wide pulse. -/
noncomputable section
namespace ClockFlow.Golden.Waves
open Finset
variable {a x y u v h k t : ℝ} {N : ℕ} {i j m n : ℤ}

def tent (h x : ℝ) := max 0 (min x (h-x))
def bump (h x : ℝ) := tent h x - tent h (-x)

theorem pos (p : 0 ≤ x) : bump h x = tent h x := by
  unfold bump tent
  rw [max_eq_left (le_trans (min_le_left _ _) (neg_nonpos.mpr p)),sub_zero]

@[simp] theorem odd (h x : ℝ) : bump h (-x) = -bump h x := by
  rw [bump,bump,neg_neg,neg_sub]

theorem under (p : 0 ≤ x) : 0 ≤ bump h x ∧ bump h x ≤ x := by
  rw [pos p,tent]
  exact ⟨le_max_left _ _,max_le p (min_le_left _ _)⟩

theorem absolute (h x : ℝ) : |bump h x| = tent h |x| := by
  rcases le_total 0 x with l|l
  · rw [abs_of_nonneg l,abs_of_nonneg (under l).1,pos l]
  · rw [abs_of_nonpos l,← abs_neg (bump h x),← odd,
      abs_of_nonneg (under (neg_nonneg.mpr l)).1,pos (neg_nonneg.mpr l)]

theorem outside (p : h ≤ |x|) : bump h x = 0 := by
  rw [← abs_eq_zero,absolute,tent,max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr p))]

theorem spatial (h x y : ℝ) : |bump h x-bump h y| ≤ |x-y| := by
  have l (x y : ℝ) : |tent h x-tent h y| ≤ |x-y| := by
    unfold tent
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    apply max_le (by simp)
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    rw [show h-x-(h-y) = -(x-y) by ring,abs_neg,max_self]
  have j (x y : ℝ) (p : 0 ≤ x) (q : y ≤ 0) : |bump h x-bump h y| ≤ |x-y| := by
    have d := under (h := h) p
    have u := under (h := h) (neg_nonneg.mpr q)
    rw [odd] at u
    rw [abs_le,abs_of_nonneg (by linarith : 0 ≤ x-y)]
    constructor <;> linarith
  rcases le_total 0 x with k|k <;> rcases le_total 0 y with g|g
  · rw [pos k,pos g]; exact l _ _
  · exact j _ _ k g
  · rw [abs_sub_comm,abs_sub_comm x]; exact j _ _ g k
  · have c := l (-x) (-y)
    rw [← pos (neg_nonneg.mpr k),← pos (neg_nonneg.mpr g),odd,odd] at c
    rw [neg_sub_neg,neg_sub_neg,abs_sub_comm y,abs_sub_comm (bump h y)] at c
    exact c

theorem edge (h k x : ℝ) : |bump h x-bump k x| ≤ |h-k| := by
  have l (y : ℝ) : |tent h y-tent k y| ≤ |h-k| := by
    unfold tent
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    apply max_le (by simp)
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    simp [show h-y-(k-y) = h-k by ring]
  rcases le_total 0 x with p|p
  · rw [pos p,pos p]; exact l _
  · have c := l (-x)
    rw [← pos (neg_nonneg.mpr p),← pos (neg_nonneg.mpr p),odd,odd,neg_sub_neg,abs_sub_comm] at c
    exact c

theorem margin (p : |x| ≤ t) (q : h ≤ t) : |bump h x| ≤ t-|x| := by
  rw [absolute,tent]
  exact max_le (sub_nonneg.mpr p) ((min_le_right _ _).trans (by linarith))

end ClockFlow.Golden.Waves
