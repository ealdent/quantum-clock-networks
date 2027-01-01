import GowdyVolumePhaseBase

/-! # Effect of a scalar subtraction on the phase relative to the carrier

No bound on the action itself is needed to compare the two tracking errors.
Only the difference of the reciprocal phases enters. -/
noncomputable section
namespace ADM.Gowdy.VolumeCutTrack
open Filter Set VolumeProp VolumeSubtract
open Weyl (phase)
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : Model E} (D : Cut A) {v : E}

/-- Absolute change in the two tracking errors at a single offset. -/
theorem phase_gap (hv : ‖v‖ = 1) (s p t d f : ℝ) :
    |‖U D.model (s+p) 0 t v - phase (p*(d-f)) • U D.model s 0 t v‖ -
      ‖U A (s+p) 0 t v - phase (p*d) • U A s 0 t v‖| ≤
      |D.action 0 t / (s+p) + p*d - (p*(d-f) + D.action 0 t / s)| := by
  have hu (x : E) : ‖phase (D.action 0 t / (s+p)) • x‖ = ‖x‖ := by
    rw [norm_smul,Weyl.phase_norm,one_mul]
  rw [D.fibre,D.fibre,← hu (U A (s+p) 0 t v - _)]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [smul_sub,show ∀ x y z : E, x-y-(x-z) = z-y from fun x y z => by abel,
    smul_smul,smul_smul,← Weyl.phase_add,← Weyl.phase_add,
    ← sub_smul,norm_smul,LinearIsometryEquiv.norm_map,hv,mul_one]
  exact VolumePhase.phase_lipschitz _ _

private theorem reciprocal {s p a f d H : ℝ} (hs : 0 < s) (hp : -s/2 ≤ p)
    (hf : |f| ≤ H) :
    |a / (s+p) + p*d - (p*(d-f) + a / s)| ≤
      2*|p| * |a / s^2 - f| + 2*|p|^2/s*H := by
  have hr : 0 < s+p := by linarith
  have h₁ : |s*p/(s+p)| ≤ 2*|p| := by
    rw [abs_div,abs_mul,abs_of_pos hs,abs_of_pos hr,div_le_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_right hp (abs_nonneg p)]
  have h₂ : |s*p/(s+p)-p| ≤ 2*|p|^2/s := by
    rw [show s*p/(s+p)-p = -(p^2)/(s+p) by field_simp; ring,abs_div,abs_neg,abs_pow,
      abs_of_pos hr,div_le_div_iff₀ hr hs]
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg |p|)]
  rw [show a / (s+p) + p*d - (p*(d-f) + a / s) =
    -(s*p/(s+p)*(a / s^2 - f) + (s*p/(s+p)-p)*f) by field_simp; ring,abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
    (mul_le_mul h₂ hf (abs_nonneg _) (by positivity))

/-- At large positive carriers the comparison is controlled by the error of
the scaled action and a reciprocal correction. The estimate works both ways. -/
theorem bound (hv : ‖v‖ = 1) {s p f H : ℝ} (hs : 0 < s) (hp : -s/2 ≤ p)
    (hf : |f| ≤ H) (t d : ℝ) :
    |‖U D.model (s+p) 0 t v - phase (p*(d-f)) • U D.model s 0 t v‖ -
      ‖U A (s+p) 0 t v - phase (p*d) • U A s 0 t v‖| ≤
      2*|p| * |D.action 0 t / s^2 - f| + 2*|p|^2/s*H :=
  (phase_gap D hv s p t d f).trans (reciprocal hs hp hf)

#print axioms phase_gap
#print axioms bound

end ADM.Gowdy.VolumeCutTrack
