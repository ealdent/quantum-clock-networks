import GowdyCrossVolumeIntegral

/-! # Attainment of the speed and inverse stability constants

The homogeneous solution with first field a + log t, constant second
field and γ = d + log t / 2 saturates the lower bound on each slice. -/

noncomputable section
namespace ADM.Gowdy.Cross.Volume
open Real Filter Set
open scoped Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

variable {L s t : ℝ} {p : ℝ × ℝ} {φ ψ γ : Field}
open scoped NNReal

theorem sharp_equations (a c d : ℝ) :
    Equations (homogeneous a 1) (fun _ => c) (homogeneous d (1/2)) := by
  rw [polarized]
  simpa only [one_pow] using
    (Gowdy.vacuum_iff_C2 (homogeneous_smooth a 1) (homogeneous_smooth d (1^2/2))).mp
      (homogeneous_vacuum a 1 d)

theorem sharp_vacuum (hL : 0 < L) (a c d : ℝ) :
    Canonical.Completion L (homogeneous a 1) (fun _ => c) (homogeneous d (1/2)) := by
  have hc : Smooth2 (fun _ => c) := contDiffOn_const
  exact ⟨homogeneous_smooth _ _,fun _ _ _ => rfl,
    (Scale.vacuum_iff hL (homogeneous_smooth _ _).regular hc.regular
      (homogeneous_smooth _ _).regular).mpr (sharp_equations a c d)⟩

theorem sharp_rate (a c : ℝ) (hp : 0 < p.1) :
    rate (homogeneous a 1) (fun _ => c) p = 3/4 := by
  have ht : dt (fun _ => c) p = 0 := (hasDerivAt_const p.1 c).deriv
  have hx : dx (fun _ => c) p = 0 := (hasDerivAt_const p.2 c).deriv
  rw [rate,ht,hx,homogeneous_t _ _ p hp,homogeneous_x,mul_div_cancel₀ _ hp.ne']
  ring

theorem sharp_deriv (hL : 0 < L) (a d τ : ℝ) :
    deriv (G L (homogeneous a 1) (homogeneous d (1/2))) τ = 3/4 := by
  have hf := homogeneous_smooth a 1
  have hg := homogeneous_smooth d (1/2)
  have hv := V_pos hL hf hg (exp_pos τ)
  rw [G_rate hL hf hg (sharp_equations a 0 d),div_eq_iff hv.ne',V,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [sharp_rate _ _ (p := (exp τ,x)) (exp_pos τ),mul_comm]

theorem sharp_inverse (hL : 0 < L) (a d : ℝ) {C : ℝ≥0}
    (hl : LipschitzWith C (Function.invFun (G L (homogeneous a 1) (homogeneous d (1/2))))) :
    4/3 ≤ (C : ℝ) := by
  have hc := clock hL (homogeneous_smooth a 1) (homogeneous_smooth d (1/2)) (sharp_equations a 0 d)
  have h := (hc.inverse_rate 0).le_of_lipschitz hl
  rw [sharp_deriv hL,Real.norm_eq_abs,abs_of_pos (by norm_num),inv_div] at h
  exact h

#print axioms sharp_equations
#print axioms sharp_vacuum
#print axioms sharp_rate
#print axioms sharp_deriv
#print axioms sharp_inverse

end ADM.Gowdy.Cross.Volume
