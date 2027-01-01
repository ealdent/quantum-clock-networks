import GowdyModeFields

/-! # Verification of the two constraints and the scalar wave equation -/
noncomputable section
namespace ADM.Gowdy.Mode
open Set
set_option maxHeartbeats 1100000

variable {k t : ℝ} (m : Mode k)

theorem phi_dt (a b θ : ℝ) (ht : 0 < t) (x : ℝ) :
    dt (m.phi a b θ) (t,x) = (b + m.p t * Real.cos (k*x+θ)) / t := by
  have h := (((Real.hasDerivAt_log ht.ne').const_mul b).const_add a).add
    ((m.dq ht).mul_const (Real.cos (k*x+θ)))
  refine h.deriv.trans ?_
  ring

theorem phi_dx (a b θ t x : ℝ) :
    dx (m.phi a b θ) (t,x) = -k * m.q t * Real.sin (k*x+θ) := by
  have h := ((((hasDerivAt_id' x).const_mul k).add_const θ).cos.const_mul (m.q t)).const_add
    (a+b*Real.log t)
  refine h.deriv.trans ?_
  ring

theorem phi_wave (a b θ : ℝ) (ht : 0 < t) (x : ℝ) :
    wave (m.phi a b θ) (t,x) = 0 := by
  let T : Field := fun z => (b + m.p z.1 * Real.cos (k*z.2+θ)) / z.1
  let X : Field := fun z => -k * m.q z.1 * Real.sin (k*z.2+θ)
  have ht' := dt_congr (f := dt (m.phi a b θ)) (g := T)
    (fun z hz => m.phi_dt a b θ hz z.2) (t,x) ht
  have hx' := dx_congr (f := dx (m.phi a b θ)) (g := X)
    (fun z _ => m.phi_dx a b θ z.1 z.2) (t,x) ht
  have ht2 := (((m.dp ht).mul_const (Real.cos (k*x+θ))).const_add b).div
    (hasDerivAt_id' t) ht.ne'
  have hx2 := (((hasDerivAt_id' x).const_mul k).add_const θ).sin.const_mul (-k * m.q t)
  rw [wave, ht'.trans ht2.deriv, hx'.trans hx2.deriv, m.phi_dt a b θ ht]
  dsimp only
  field_simp
  ring

theorem gamma_dt (a b d θ : ℝ) (ht : 0 < t) (x : ℝ) :
    dt (m.gamma b d θ) (t,x) = energy (m.phi a b θ) (t,x) := by
  have h := ((m.drift_deriv b d ht).add
    (((m.dq ht).const_mul b).mul_const (Real.cos (k*x+θ)))).add
    ((((m.dp ht).mul (m.dq ht)).div_const 2).mul_const (Real.cos (k*x+θ)^2))
  refine h.deriv.trans ?_
  rw [energy, m.phi_dt a b θ ht, m.phi_dx, mul_pow (-k * m.q t),
    show Real.sin (k*x+θ)^2 = 1 - Real.cos (k*x+θ)^2 from
      eq_sub_of_add_eq (Real.sin_sq_add_cos_sq _)]
  dsimp only
  field_simp
  ring

theorem gamma_dx (a b d θ : ℝ) (ht : 0 < t) (x : ℝ) :
    dx (m.gamma b d θ) (t,x) = flux (m.phi a b θ) (t,x) := by
  have hc := (((hasDerivAt_id' x).const_mul k).add_const θ).cos
  have h := ((hc.const_mul (b*m.q t)).const_add (m.drift b d t)).add
    ((hc.pow 2).const_mul (m.p t * m.q t / 2))
  refine h.deriv.trans ?_
  rw [flux, m.phi_dt a b θ ht, m.phi_dx]
  norm_num
  field_simp
  ring

theorem reduced (a b d θ : ℝ) : Reduced (m.phi a b θ) (m.gamma b d θ) :=
  fun p hp => ⟨m.phi_wave a b θ hp p.2, m.gamma_dt a b d θ hp p.2, m.gamma_dx a b d θ hp p.2⟩

/-- A smooth toroidal family with arbitrary homogeneous and mode data. -/
theorem toroidal {n : ℕ} (f : Mode (n : ℝ)) (a b d θ : ℝ) :
    Regular (f.phi a b θ) ∧ Regular (f.gamma b d θ) ∧
    Reduced (f.phi a b θ) (f.gamma b d θ) ∧
    (∀ t, Function.Periodic (fun x => f.phi a b θ (t,x)) (2 * Real.pi)) ∧
    (∀ t, Function.Periodic (fun x => f.gamma b d θ (t,x)) (2 * Real.pi)) :=
  ⟨f.phi_regular a b θ, f.gamma_regular b d θ, f.reduced a b d θ,
    f.phi_periodic a b θ, f.gamma_periodic b d θ⟩

#print axioms phi_dt
#print axioms phi_dx
#print axioms phi_wave
#print axioms gamma_dt
#print axioms gamma_dx
#print axioms reduced
#print axioms toroidal
end ADM.Gowdy.Mode
