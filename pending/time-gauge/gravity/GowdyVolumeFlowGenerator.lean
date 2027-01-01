import GowdyVolumeFlowDerivative

/-! # The exact signed-scale generator, including its linear term -/
noncomputable section
namespace ADM.Gowdy.VolumeFlow
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealWindow Set
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped ComplexConjugate
variable {c t : ℝ} {f : ℝ → Kin E} {u v x z : Kin E} {P C : E →L[ℂ] E}

variable [CompleteSpace E]
open VolumeProp
variable (A : Model E)

theorem total_rate (a b : ℝ) {w : Kin E} (hz : TimesK z x) (hw : TimesK x w) :
    HasDerivAt (fun t => (history A).U a t x)
      ((-Complex.I) • (Lift (A.P b) ((history A).U a b x) +
        Lift (A.C b) ((history A).U a b z) - (3/4:ℝ) • (history A).U a b w)) b := by
  have h := position_rate A a b hz hw
  let F := ArealFourier.fourier (E := E)
  have hf {f : ℝ → Kin E} {u : Kin E} (h : HasDerivAt (fun t => F (f t)) (F u) b) :
      HasDerivAt f u b := by
    have hh := compose F.symm.toLinearIsometry.toContinuousLinearMap h
    change HasDerivAt (fun t => F.symm (F (f t))) (F.symm (F u)) b at hh
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hh
  apply hf
  refine h.congr_deriv ?_
  unfold F
  rw [lift_fourier,lift_fourier,map_smul,map_sub,map_add,← Complex.coe_smul,← Complex.coe_smul,
    map_smul,smul_sub,neg_smul,neg_smul,sub_neg_eq_add,smul_comm Complex.I]

#print axioms total_rate

end ADM.Gowdy.VolumeFlow
