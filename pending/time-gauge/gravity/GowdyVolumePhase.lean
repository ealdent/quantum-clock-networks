import GowdyVolumePhaseExact

/-! # Phase concentration in the comoving frame

The fixed reference state controls an entire range of shifts.
The first term is the size of the interaction fluctuation. The
second accounts for replacing the exact coefficient by the shift p.
-/
noncomputable section
namespace ADM.Gowdy.VolumePhase
open Filter Set VolumeProp
open ADM.Quantum.TorusUnitary
attribute [local instance] Path.realE
open Weyl (phase)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model E) (v : E)


theorem scale_le {s p : ℝ} (hs : 0 < s) (hp : -s/2 ≤ p) :
    |s*p/(s+p)| ≤ 2 * |p| := by
  have hsp : 0 < s+p := by linarith
  rw [abs_div,abs_of_pos hsp,abs_mul,abs_of_pos hs,div_le_iff₀ hsp]
  have hh : s ≤ 2 * (s+p) := by linarith
  exact (mul_le_mul_of_nonneg_right hh (abs_nonneg p)).trans_eq (by ring)

theorem scale_error {s p : ℝ} (hs : 0 < s) (hp : -s/2 ≤ p) :
    |s*p/(s+p)-p| ≤ 2 * |p| * (|p|/s) := by
  have hsp : 0 < s+p := by linarith
  have hid : s*p/(s+p) - p = -(s*p/(s+p)) * (p/s) := by field_simp; ring
  rw [hid,abs_mul,abs_neg,abs_div p s,abs_of_pos hs]
  exact mul_le_mul_of_nonneg_right (scale_le hs hp) (by positivity)

/-- Linear phase comparison for either time orientation, including
negative shifts down to half the reference scale. -/
theorem concentration {s p t ε H : ℝ} (hs : 0 < s) (hp : -s/2 ≤ p) (hv : ‖v‖ = 1)
    (he : ∀ r ∈ uIcc 0 t, residual A v s r ≤ ε)
    (hH : ∀ r ∈ uIcc 0 t, μ A v s r ≤ H) :
    ‖U A (s+p) 0 t v - phase (p * action A v s t) • U A s 0 t v‖ ≤
      2 * |t| * |p| * (ε + |p|/s * H) := by
  have hsp : 0 < s+p := by linarith
  have hε : 0 ≤ ε := (norm_nonneg _).trans (he 0 left_mem_uIcc)
  have h₁ := concentration_exact A v hs.ne' hsp.ne' he
  have h₂ := angle_error A v (s := s) (t := t) hv (s*p/(s+p)) p
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans ?_)
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (scale_le hs hp) (abs_nonneg t)) hε
  have h₄ := mul_le_mul (scale_error hs hp) (action_bound A v hH) (abs_nonneg _) (by positivity)
  exact (add_le_add h₃ h₄).trans_eq (by ring)

#print axioms scale_le
#print axioms scale_error
#print axioms concentration

end ADM.Gowdy.VolumePhase
