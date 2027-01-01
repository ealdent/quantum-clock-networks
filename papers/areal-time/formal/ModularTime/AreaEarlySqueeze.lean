import ModularTime.AreaEarlyEnergyUniform

/-! Both signs of the angular inequality are attained by pure
covariances in the plane spanned by the two references. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Cov
set_option maxHeartbeats 1350000

variable {A B : Cov} {e s : ℝ}

def oriented (A B : Cov) (e s : ℝ) :=
  let c := A.loss B
  let t := -s*√(e*(e+4))/√(c*(c+4))
  Cov.combine (1+e/2-t*(1+c/2)) t A B

theorem combine_left (A B : Cov) (u t : ℝ) :
    A.form (Cov.combine u t A B) = u*A.form A+t*A.form B := by
  unfold Cov.combine form
  dsimp only
  ring

theorem combine_right (A B : Cov) (u t : ℝ) :
    B.form (Cov.combine u t A B) = u*A.form B+t*B.form B := by
  unfold Cov.combine form
  dsimp only
  ring

theorem oriented_exact (ha : A.ground) (hb : B.ground) (hc : 0 < A.loss B)
    (he : 0 ≤ e) (hs : s^2 = 1) :
    (oriented A B e s).ground ∧ A.loss (oriented A B e s) = e ∧
    B.loss (oriented A B e s) =
      A.loss B+(1+A.loss B/2)*e+s*√(A.loss B*(A.loss B+4))*√(e*(e+4))/2 := by
  let c := A.loss B
  let t := -s*√(e*(e+4))/√(c*(c+4))
  let u := 1+e/2-t*(1+c/2)
  let V := Cov.combine u t A B
  have hp : 0 < c*(c+4) := mul_pos hc (add_pos hc (by norm_num))
  have ht : t^2*(c*(c+4)) = e*(e+4) := by
    unfold t
    rw [div_pow,mul_pow,neg_sq,hs,sq_sqrt (by positivity),sq_sqrt hp.le,
      div_mul_cancel₀ _ hp.ne',one_mul]
  have hf : A.form B = c+2 := by unfold c loss;ring
  have hd : V.det = 1 := by
    rw [show V = Cov.combine u t A B from rfl,combine_det ha hb]
    change (u+t)^2+u*t*c = 1
    unfold u
    linear_combination -ht/4
  have hv : A.form V = e+2 := by
    rw [show V = Cov.combine u t A B from rfl,combine_left,self ha,hf]
    unfold u
    ring
  have hq : 0 < V.P := by
    have h := trace_identity A V
    rw [ha.2,hd,hv] at h
    have h0 : 0 < A.P*V.P*(e+2) := by
      rw [h]
      exact add_pos_of_nonneg_of_pos (by positivity) (by have := ha.1;positivity)
    exact pos_of_mul_pos_right (pos_of_mul_pos_left h0 (by positivity)) ha.1.le
  refine ⟨⟨hq,hd⟩,sub_eq_iff_eq_add.mpr hv,?_⟩
  have hk : t*(c*(c+4)) = -s*√(e*(e+4))*√(c*(c+4)) := by
    have hroot := sqrt_pos.mpr hp
    unfold t
    field_simp
    rw [sq_sqrt hp.le]
    ring
  change B.form (Cov.combine u t A B)-2 = c+(1+c/2)*e+s*√(c*(c+4))*√(e*(e+4))/2
  rw [combine_right,self hb,hf]
  unfold u
  linear_combination -hk/2

end ModularTime.Gowdy.Early
