import Frontiers.path_capacity.extensions.CrossingCode

/-! Keep the priors and endpoint overlap of the certified code fixed.
Write x for the cosine of the path budget. The even eigenvalues stay
positive with a uniform gap on the entire remaining quarter circle. -/
namespace PathCode
open Real
noncomputable section

def spread (x : ℝ) := remTrace^2 - 4*ends*middle*(overlap-x)
def sep (x : ℝ) := Real.sqrt (spread x)
def bot (x : ℝ) := (remTrace - sep x)/2
def top (x : ℝ) := (remTrace + sep x)/2
def pathInfo (x : ℝ) := negMulLog oddVal + negMulLog (bot x) + negMulLog (top x)
def pairInfo (x : ℝ) := binEntropy ((1-x)/2)
def valid (x : ℝ) := 0 ≤ x ∧ x ≤ far

variable {x y : ℝ}

theorem far_valid : valid far := ⟨by linarith [far_box.1],le_rfl⟩

theorem valid.upper (h : valid x) : x ≤ 0.131 := by linarith [h.2,far_box.2]

theorem spread_box (h : valid x) : 0.637^2 ≤ spread x ∧ spread x ≤ 0.662^2 := by
  have a := h.1
  have b := h.upper
  unfold spread remTrace oddVal ends middle overlap
  constructor <;> linarith

theorem sep_box (h : valid x) : 0.637 ≤ sep x ∧ sep x ≤ 0.662 :=
  ⟨le_sqrt_of_sq_le (spread_box h).1,sqrt_le_iff.mpr ⟨by norm_num,(spread_box h).2⟩⟩

theorem sep_sq (h : valid x) : sep x^2 = spread x :=
  Real.sq_sqrt ((sq_nonneg _).trans (spread_box h).1)

theorem bot_box (h : valid x) : 0.012 ≤ bot x ∧ bot x ≤ 0.025 := by
  obtain ⟨l,r⟩ := sep_box h
  unfold bot remTrace
  constructor <;> linarith [odd_box.1,odd_box.2]

theorem top_box (h : valid x) : 0.661 ≤ top x ∧ top x ≤ 0.675 := by
  obtain ⟨l,r⟩ := sep_box h
  unfold top remTrace
  constructor <;> linarith [odd_box.1,odd_box.2]

theorem even_sum (x : ℝ) : bot x + top x = remTrace := by unfold bot top;ring

theorem even_product (h : valid x) : bot x * top x = ends*middle*(overlap-x) := by
  have q := sep_sq h
  unfold spread at q
  unfold bot top
  linear_combination -q/4

theorem movement (h : valid x) (g : valid y) (e : x ≤ y) :
    0.09 * (y-x) ≤ bot x - bot y := by
  have s := sep_sq h
  have t := sep_sq g
  have a : (bot x - bot y)*(sep y + sep x) = 2*ends*middle*(y-x) := by
    unfold spread at s t
    unfold bot
    linear_combination (t-s)/2
  have n : 0 < sep y + sep x := by linarith [(sep_box h).1,(sep_box g).1]
  apply le_of_mul_le_mul_right _ n
  rw [a]
  have u := mul_le_mul_of_nonneg_left
    (add_le_add (sep_box g).2 (sep_box h).2) (sub_nonneg.mpr e)
  unfold ends middle
  linarith

end
end PathCode
