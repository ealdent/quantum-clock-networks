import ModularTime.AreaGeometry

/-! A pure covariance on two prescribed equal occupation circles.
The allowed excess can be strictly larger than the midpoint price. -/
noncomputable section
namespace ModularTime.Gowdy.Cov
open Real
set_option maxHeartbeats 1000000
variable {A B W : Cov} {e : ℝ}

def normal (A B : Cov) : Cov :=
  ⟨2*(A.P*B.R-A.R*B.P),2*(A.R*B.Q-A.Q*B.R),A.P*B.Q-A.Q*B.P⟩

theorem normal_data (A B : Cov) :
    A.form (normal A B) = 0 ∧ B.form (normal A B) = 0 ∧
    (normal A B).det = 4*A.det*B.det - (A.form B)^2 := by
  unfold normal det form
  dsimp only
  exact ⟨by ring,by ring,by ring⟩

theorem loss_zero_eq (ha : A.ground) (hb : B.ground) (h : A.loss B = 0) : A = B := by
  have he := trace_identity A B
  rw [ha.2,hb.2,show A.form B = 2 from sub_eq_zero.mp h] at he
  have hp : A.P = B.P := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith only [he,sq_nonneg (A.R*B.P-B.R*A.P),sq_nonneg (A.P-B.P)]
  have hr : A.R = B.R := by
    have hz : A.R*B.P-B.R*A.P = 0 := sq_eq_zero_iff.mp (by rw [hp] at he ⊢; linarith)
    rw [hp] at hz
    exact mul_right_cancel₀ hb.1.ne' (sub_eq_zero.mp hz)
  have hq : A.Q = B.Q := by
    have h1 := ha.2
    have h2 := hb.2
    unfold det at h1 h2
    rw [hp,hr] at h1
    exact mul_left_cancel₀ hb.1.ne' (by linarith)
  cases A
  cases B
  simp_all only

theorem unit_normal (ha : A.ground) (hb : B.ground) :
    ∃ W : Cov, A.form W = 0 ∧ B.form W = 0 ∧ W.det = -1 := by
  rcases (nonneg ha hb.phys).eq_or_lt with h|h
  · obtain rfl := loss_zero_eq ha hb h.symm
    have hp := ha.1
    refine ⟨⟨0,2*A.R/A.P,1⟩,?_,?_,?_⟩ <;> simp only [form,det] <;>
      field_simp <;> ring
  let V := normal A B
  obtain ⟨h1,h2,h3⟩ := normal_data A B
  have h0 : 0 < -V.det := by
    unfold V
    rw [h3,ha.2,hb.2]
    unfold loss at h
    nlinarith
  let c := √(-V.det)
  have hc : 0 < c := sqrt_pos.mpr h0
  have hh (C : Cov) : C.form ⟨V.P/c,V.Q/c,V.R/c⟩ = C.form V/c := by
    unfold form; dsimp only; ring
  refine ⟨⟨V.P/c,V.Q/c,V.R/c⟩,?_,?_,?_⟩
  · rw [hh,show A.form V = 0 from h1,zero_div]
  · rw [hh,show B.form V = 0 from h2,zero_div]
  · change V.P/c*(V.Q/c)-(V.R/c)^2 = -1
    rw [div_mul_div_comm,div_pow,← sq,← sub_div,div_eq_iff (by positivity)]
    exact (show V.det = -1*c^2 by rw [show c^2 = -V.det from sq_sqrt h0.le];ring)

end ModularTime.Gowdy.Cov
