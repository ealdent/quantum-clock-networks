import ModularTime.AreaEarlyTransport

/-! Two error bounds for changing the reference used for a physical
marginal. Each separates the reference cost and the angular term. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Filter Topology Cov
set_option maxHeartbeats 1200000

variable {A B V : Cov}

theorem angular_abs (ha : A.ground) (hb : B.ground) (hv : V.phys) :
    |2*(B.loss V-A.loss B-A.loss V)-A.loss B*A.loss V| ≤
      √(A.loss B*(A.loss B+4))*√(A.loss V*(A.loss V+4)) := by
  have hc := nonneg ha hb.phys
  have he := nonneg ha hv
  rw [← Real.sqrt_mul (by positivity)]
  exact le_sqrt_of_sq_le (by rw [sq_abs];exact angular ha hb hv)

theorem angular_error {b c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : |2*(b-c-e)-c*e| ≤ √(c*(c+4))*√(e*(e+4))) :
    |b-c| ≤ (c+2)*e + √(c*(c+4))*√e := by
  have ha : √(e*(e+4)) ≤ e+2*√e := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [sq_sqrt he,mul_nonneg he (sqrt_nonneg e)]
  have hd : √(c*(c+4)) ≤ c+2 :=
    sqrt_le_iff.mpr ⟨by positivity,by linarith⟩
  have hu := h.trans (mul_le_mul_of_nonneg_left ha (sqrt_nonneg _))
  rw [abs_le] at hu ⊢
  constructor <;> linarith only [hu.1,hu.2,mul_le_mul_of_nonneg_right hd he,
    mul_nonneg hc he,he]

theorem fluctuation_bound (ha : A.ground) (hb : B.ground) (hv : V.phys) :
    |B.loss V-A.loss B| ≤
      (A.loss B+2)*A.loss V+√(A.loss B*(A.loss B+4))*√(A.loss V) :=
  angular_error (nonneg ha hb.phys) (nonneg ha hv) (angular_abs ha hb hv)

theorem late_bound (ha : A.ground) (hb : B.ground) (hv : V.phys) :
    |B.loss V-A.loss V| ≤
      (A.loss V+2)*A.loss B+√(A.loss V*(A.loss V+4))*√(A.loss B) := by
  apply angular_error (nonneg ha hv) (nonneg ha hb.phys)
  rw [sub_right_comm,mul_comm (A.loss V) (A.loss B),mul_comm (√_)]
  exact angular_abs ha hb hv

end ModularTime.Gowdy.Early
