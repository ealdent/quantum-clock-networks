import ModularTime.AreaDateSupport

/-! The two branches of the supporting surface. The switch occurs at y^4+y^2=1. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

variable {y t x : ℝ}

theorem first_contact (hy : 0 < y) (ht : 0 < t) (hl : t < 1)
    (he : y^2*t*(t+2) = 1) (hx : x^2 = t*(1+y^2)-1) :
    Contact x y (y*t^2) (1/(1+x^2)^2) := by
  refine ⟨hy,?_,by positivity,?_,Or.inl rfl,?_⟩
  · exact (mul_lt_mul_of_pos_left (show t^2 < 1 by nlinarith) hy).trans_eq (mul_one _)
  · have hi : 1+x^2=t*(1+y^2) := by linarith only [hx]
    rw [hi,line]
    field_simp
  · have hi : 1+x^2=t*(1+y^2) := by linarith only [hx]
    unfold risk line
    rw [hi,hx]
    field_simp
    linear_combination -(1-t)^2 * he

theorem zero_contact (hy : 0 < y) (hl : y < 1) (he : 1 ≤ y^2+y^4) :
    Contact 0 y (y*(1-y^2)) (1/((1-y^2)*(1+y^2)^2)) := by
  have hp : 0 < 1-y^2 := by nlinarith
  refine ⟨hy,?_,by positivity,?_,Or.inr ⟨rfl,?_⟩,?_⟩
  · exact (mul_lt_mul_of_pos_left (sub_lt_self 1 (sq_pos_of_pos hy)) hy).trans_eq (mul_one _)
  · unfold line
    field_simp
  · rw [le_div_iff₀ (by positivity : 0 < (1-y^2)*(1+y^2)^2)]
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg y)]
  · unfold risk line
    field_simp
    ring

theorem first_parameters (ht : 0 < t) (hl : t < 1) (he : y^2*t*(t+2) = 1)
    (hx : x^2 = (t^2+t-1)/(t+2)) :
    x^2 = t*(1+y^2)-1 ∧ x^2 < (y*t^2)^2 := by
  have h : 0 < t+2 := by positivity
  rw [eq_div_iff h.ne'] at hx
  constructor
  · apply mul_right_cancel₀ h.ne'
    linarith only [he,hx]
  · apply lt_of_mul_lt_mul_right _ h.le
    have hj : 0 < (1-t)^2*(1+t) := by
      have := sub_pos.mpr hl
      positivity
    linarith only [hx,hj,congrArg (t^3 * ·) he]

theorem top_contact (hy : 1 ≤ y) {u v c m : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hm : 0 ≤ m) (hl : 2*m*c=line y) :
    cost (line y) m (y-c) c ≤ cost (line y) m u v := by
  have hs : 0 ≤ 2*(u+v)*y+y^2-1 := by
    have hy' : 0 < y := by linarith
    linarith only [show 1 ≤ y^2 by nlinarith,show 0 ≤ 2*(u+v)*y by positivity]
  have he : 0 ≤ risk (u+v) - risk y + line y*(u+v-y) := by rw [high_gap]; positivity
  unfold cost
  rw [sub_add_cancel,← hl]
  rw [← hl] at he
  linarith only [he,mul_nonneg hm (sq_nonneg (v-c))]

theorem Contact.extend {c m u v k b : ℝ} (h : Contact x y c m)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : 0 ≤ k) (hk1 : k ≤ 1) (hb : k*b = c) :
    cost (line y) (k*m) (y-b) b ≤ cost (line y) (k*m) u v := by
  have he := h.dual (u:=u+(1-k)*v)
    (add_nonneg hu (mul_nonneg (sub_nonneg.mpr hk1) hv)) (k*v)
  unfold cost at *
  rw [sub_add_cancel,← h.slope,← hb]
  rw [show u+(1-k)*v+k*v = u+v by ring,← h.joint,← h.slope,← hb] at he
  linarith only [he,mul_nonneg (mul_nonneg (mul_nonneg hk h.nonneg.le)
    (sub_nonneg.mpr hk1)) (sq_nonneg (v-b))]

end ModularTime.Gowdy.HistoryReader.Date
