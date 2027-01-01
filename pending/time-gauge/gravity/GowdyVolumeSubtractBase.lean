import GowdyVolumeFlowGenerator
import GowdyVolumeFlowCone

/-! # Positive scalar subtractions in the logarithmic volume clock

The allowed scalar at each time is characterized by a form inequality.
After subtraction the interaction is still positive on the full wave
space, so the volume probability cone keeps its speed 3/4. -/
noncomputable section
namespace ADM.Gowdy.VolumeSubtract
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp VolumeFlow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]


structure Cut (A : Model E) where
  amount : ℝ → ℝ
  cont : Continuous amount
  le : ∀ b x, amount b * ‖x‖^2 ≤ (⟪x,A.C b x⟫_ℂ).re

omit [CompleteSpace E] in
theorem sub_form (B : E →L[ℂ] E) (c : ℝ) (x : E) :
    (⟪x,(B - c • (1 : E →L[ℂ] E)) x⟫_ℂ).re = (⟪x,B x⟫_ℂ).re - c * ‖x‖^2 := by
  have hx : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,inner_sub_right,← Complex.coe_smul,
    inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul,hx]

variable {A : Model E} (d : Cut A)

/-- Time-dependent scalar removal from C, before dividing by signed scale. -/
def Cut.model : Model E where
  P := A.P
  C t := A.C t - d.amount t • (1 : E →L[ℂ] E)
  P_cont := A.P_cont
  C_cont := A.C_cont.sub (d.cont.smul continuous_const)
  P_sa := A.P_sa
  C_sa t := (A.C_sa t).sub (IsSelfAdjoint.smul
    (show IsSelfAdjoint (d.amount t) from rfl)
    (show IsSelfAdjoint (1 : E →L[ℂ] E) by rw [IsSelfAdjoint,star_one]))
  C_pos t x := (sub_form (A.C t) (d.amount t) x).symm ▸ sub_nonneg.mpr (d.le t x)

theorem Cut.form (t : ℝ) (x : E) :
    (⟪x,d.model.C t x⟫_ℂ).re = (⟪x,A.C t x⟫_ℂ).re - d.amount t * ‖x‖^2 :=
  sub_form _ _ _

theorem Cut.ham_apply (k t : ℝ) (x : E) :
    ham d.model k t x = ham A k t x - ((d.amount t / k:ℝ):ℂ) • x := by
  simp only [ham,model,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,Complex.coe_smul,
    smul_sub,smul_smul,div_eq_mul_inv,mul_comm (d.amount t),add_sub_assoc]

def Cut.action (a b : ℝ) := ∫ t in a..b, d.amount t

theorem Cut.action_deriv (a b : ℝ) : HasDerivAt (d.action a) (d.amount b) b :=
  intervalIntegral.integral_hasDerivAt_right (d.cont.intervalIntegrable a b)
    d.cont.stronglyMeasurable.stronglyMeasurableAtFilter d.cont.continuousAt

theorem Cut.action_self (a : ℝ) : d.action a a = 0 :=
  intervalIntegral.integral_same

theorem Cut.cone (a b c : ℝ) (hab : a ≤ b) (x : Kin E) :
    ‖left (c + 3/4*(b-a)) (ArealFourier.fourier ((history d.model).U a b x))‖^2 ≤
      ‖left c (ArealFourier.fourier x)‖^2 :=
  VolumeFlow.cone d.model a b c hab x

#print axioms Cut
#print axioms sub_form
#print axioms Cut.model
#print axioms Cut.form
#print axioms Cut.ham_apply
#print axioms Cut.action
#print axioms Cut.action_deriv
#print axioms Cut.action_self
#print axioms Cut.cone

end ADM.Gowdy.VolumeSubtract
