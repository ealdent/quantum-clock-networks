import ModularTime.AreaAllocBend

/-! A single explicit perturbation of the input. It preserves the output
angle and lowers the quadratic objective unless the stationarity equation holds. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Allocation
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def toll (k x t : ℝ) := t^2/2+k*(1-cos x)
def move (k x t : ℝ) := (t-k*sin x)/(1+k)

variable {k : ℝ}

theorem toll_nonneg (hk : 0 ≤ k) (x t : ℝ) : 0 ≤ toll k x t :=
  add_nonneg (by positivity) (mul_nonneg hk (sub_nonneg.mpr (cos_le_one x)))

theorem improvement (hk : 0 ≤ k) (x t : ℝ) :
    toll k (x+move k x t) (t-move k x t)+(1+k)*(move k x t)^2/2 ≤ toll k x t := by
  have hl := mul_le_mul_of_nonneg_left (lower_cos x (move k x t)) hk
  have he : (1+k)*move k x t=t-k*sin x := mul_div_cancel₀ _ (by positivity)
  unfold toll
  linarith only [hl,congrArg (fun z : ℝ => z*move k x t) he]

theorem strict_improvement (hk : 0 ≤ k) {x t : ℝ}
    (h : toll k x t ≤ toll k (x+move k x t) (t-move k x t)) :
    t=k*sin x := by
  have hz : (move k x t)^2=0 := by
    apply le_antisymm _ (sq_nonneg _)
    apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < 1+k)
    linarith only [h,improvement hk x t]
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp hz)).resolve_right
    (by positivity))

theorem same_cos {k u x y : ℝ} (hx : cos x=u) (hy : cos y=u) :
    cos (x+k*sin x)=cos (y+k*sin y) := by
  have he : sin x^2 = sin y^2 := by
    have h1 := sin_sq_add_cos_sq x
    have h2 := sin_sq_add_cos_sq y
    rw [hx] at h1
    rw [hy] at h2
    linarith only [h1,h2]
  rw [cos_add,cos_add,hx,hy]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · rw [h]
  rw [h,mul_neg,cos_neg,sin_neg,neg_mul_neg]

end ModularTime.Gowdy.HistoryReader.Allocation
