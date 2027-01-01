import GowdyCrossMapBend

/-! # Generating two-polarization Gowdy solutions

The transformed fields satisfy both nonlinear equations and preserve
the constraint current pointwise. The Jacobian detects when their two
gradients are linearly independent.
-/
noncomputable section
namespace ADM.Gowdy.Cross
open Real Filter
open scoped Topology
set_option maxHeartbeats 760000
set_option maxRecDepth 2600

variable {f ψ γ : Field} {p : ℝ × ℝ}

theorem dual_wave (hf : Smooth2 f) (h : Dual f ψ) (hp : 0 < p.1) :
    wave ψ p = 2 * dx f p := by
  have h₁ : dt (dt ψ) p = dx f p + p.1 * dt (dx f) p := by
    rw [dt_congr h.t p hp]
    have he := ((hasDerivAt_id' p.1).mul (hf.regular.tx p hp)).deriv
    rw [one_mul] at he
    exact he
  have h₂ : dx (dx ψ) p = p.1 * dx (dt f) p := by
    rw [dx_congr h.x p hp]
    exact ((hf.regular.xt p hp).const_mul p.1).deriv
  rw [wave, h₁, h₂, h.t p hp, hf.regular.mixed p hp, mul_div_cancel_left₀ _ hp.ne']
  ring

/-- The defect of the first equation is a scalar multiple of the original wave. -/
theorem first_bend_defect (hf : Smooth2 f) (h : Dual f ψ) (hp : 0 < p.1) :
    first (bend f) ψ p = -tanh (f p) * wave f p := by
  rw [first, wave_bend hf hp, weight_bend, h.t p hp, h.x p hp]
  field_simp
  ring

theorem first_bend (hf : Smooth2 f) (h : Dual f ψ) (hw : wave f p = 0) (hp : 0 < p.1) :
    first (bend f) ψ p = 0 := by
  rw [first_bend_defect hf h hp, hw, mul_zero]

theorem second_bend (hf : Smooth2 f) (h : Dual f ψ) (hp : 0 < p.1) :
    second (bend f) ψ p = 0 := by
  rw [second, dual_wave hf h hp, dt_bend hf hp, dx_bend hf hp, h.t p hp, h.x p hp]
  field_simp
  ring

theorem density_bend (hf : Smooth2 f) (h : Dual f ψ) (hp : 0 < p.1) :
    density (bend f) ψ p = energy f p := by
  unfold density energy
  rw [weight_bend, dt_bend hf hp, dx_bend hf hp, h.t p hp, h.x p hp]
  field_simp
  ring

theorem current_bend (hf : Smooth2 f) (h : Dual f ψ) (hp : 0 < p.1) :
    current (bend f) ψ p = flux f p := by
  unfold current flux
  rw [weight_bend, dt_bend hf hp, dx_bend hf hp, h.t p hp, h.x p hp]
  field_simp
  ring

theorem equations_bend (hf : Smooth2 f) (h : Dual f ψ) (hr : Reduced f γ) :
    Equations (bend f) ψ γ := by
  intro p hp
  obtain ⟨hw, ht, hx⟩ := hr p hp
  exact ⟨first_bend hf h hw hp, second_bend hf h hp,
    ht.trans (density_bend hf h hp).symm, hx.trans (current_bend hf h hp).symm⟩

theorem jac_bend (hf : Smooth2 f) (h : Dual f ψ) (hp : 0 < p.1) :
    jac (bend f) ψ p = -p.1 * tanh (f p) * (dt f p ^ 2 - dx f p ^ 2) := by
  rw [jac, dt_bend hf hp, dx_bend hf hp, h.t p hp, h.x p hp]
  ring

theorem jac_bend_ne_zero_iff (hf : Smooth2 f) (h : Dual f ψ) (hp : 0 < p.1) :
    jac (bend f) ψ p ≠ 0 ↔ f p ≠ 0 ∧ dt f p ^ 2 ≠ dx f p ^ 2 := by
  rw [jac_bend hf h hp, tanh_eq_sinh_div_cosh]
  simp [mul_eq_zero, hp.ne', div_eq_zero_iff, (cosh_pos (f p)).ne', sinh_eq_zero, sub_eq_zero]

#print axioms dual_wave
#print axioms first_bend_defect
#print axioms first_bend
#print axioms second_bend
#print axioms density_bend
#print axioms current_bend
#print axioms equations_bend
#print axioms jac_bend
#print axioms jac_bend_ne_zero_iff

end ADM.Gowdy.Cross
