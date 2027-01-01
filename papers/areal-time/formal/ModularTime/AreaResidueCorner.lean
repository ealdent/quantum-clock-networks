import ModularTime.AreaResidueUpper

/-! The boundary of the minimizing segment at inverse phase spacing two.
A trial on the diagonal controls the upper error to quadratic order. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.PhaseLattice
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def endpt : ℝ := √2-1
def line (e : ℝ) := 2-(1-endpt)*e

theorem end_range : 0 < endpt ∧ endpt ≤ 1/2 := by
  unfold endpt
  have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor <;> nlinarith only [h,sqrt_nonneg 2]

theorem end_eq : endpt*(endpt+2)=1 := by
  unfold endpt
  linarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem end_poly : endpt^2+2*endpt=1 := by linarith only [end_eq]

variable {s r e : ℝ} {n : ℕ}

theorem trial (he : e ∈ Icc (0:ℝ) 1) :
    let t := endpt+e/2
    Ready t t (2-e) 1 ∧ price t t (2-e) 1 = line e+e^2/2 := by
  dsimp only
  have ht : endpt+e/2 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [end_range.1,he.1],by linarith only [end_range.2,he.2]⟩
  rw [diagonal ht]
  refine ⟨⟨by linarith only [he.1,end_range.1],ht.2,
    by linarith only [he.2],⟨ht.1,by linarith only [ht.2,he.2]⟩,?_⟩,?_⟩
  · push_cast
    linarith only [end_eq,pow_le_of_le_one he.1 he.2 (show 2 ≠ 0 by decide),he.1]
  unfold line
  ring

theorem touch (hs : 0 ≤ s) (hr : 0 ≤ r) :
    2*√(s*r) ≤ (endpt+2)*s+endpt*r := by
  have hp := end_range.1
  have hl := sq_nonneg (√((endpt+2)*s)-√(endpt*r))
  rw [sub_sq,sq_sqrt (by positivity),sq_sqrt (by positivity),mul_assoc,
    ← sqrt_mul (by positivity),show (endpt+2)*s*(endpt*r) = s*r by
      linear_combination s*r*end_eq] at hl
  linarith only [hl]

theorem penalty (he : 0 ≤ e) (hs : s ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 2) :
    e/(2*√2)*(s-r) ≤ (√s-√r)^2/2+e^2 := by
  have hp : 0 < √2 := by positivity
  have h₁ : √s ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hs.2]⟩
  have h₃ : (√s+√r)/(2*√2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    have hh := Real.sqrt_le_sqrt hr.2
    have et := end_range.1
    unfold endpt at et
    linarith only [h₁,hh,et]
  have h₄ : s-r = (√s-√r)*(√s+√r) := by
    linarith only [sq_sqrt hs.1,sq_sqrt hr.1]
  rw [h₄,show e/(2*√2)*((√s-√r)*(√s+√r)) =
      e*((√s+√r)/(2*√2))*(√s-√r) by ring]
  have h₅ := pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right he h₃) 2
  linarith only [sq_nonneg (e*((√s+√r)/(2*√2))-(√s-√r)),h₅,sq_nonneg e]

end ModularTime.Gowdy.HistoryReader.PhaseLattice
