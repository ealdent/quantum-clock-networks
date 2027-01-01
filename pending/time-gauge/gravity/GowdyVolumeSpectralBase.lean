import TorusUnitaryBase
import Mathlib.MeasureTheory.Measure.Stieltjes

/-! # Continuous resolution of the identity

The hypotheses use only strong continuity and monotonicity of the
squared norm on each input, with the two normalizing limits. -/

noncomputable section
namespace ADM.Gowdy.VolumeSpectral
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2900

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure Family (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  P : ℝ → E →L[ℂ] E
  continuous : ∀ x, Continuous (fun r => P r x)
  self : ∀ r, IsSelfAdjoint (P r)
  idem : ∀ r x, P r (P r x) = P r x
  mono : ∀ x, Monotone (fun r => ‖P r x‖^2)
  bot : ∀ x, Tendsto (fun r => ‖P r x‖^2) atBot (𝓝 0)
  top : ∀ x, Tendsto (fun r => ‖P r x‖^2) atTop (𝓝 (‖x‖^2))

namespace Family

variable (F : Family E)

def cdf (x : E) : StieltjesFunction where
  toFun r := ‖F.P r x‖^2
  mono' := F.mono x
  right_continuous' _ := ((F.continuous x).norm.pow 2).continuousWithinAt

def μ (x : E) : Measure ℝ := (F.cdf x).measure

theorem cdf_apply (x : E) (t : ℝ) : F.cdf x t = ‖F.P t x‖^2 := rfl

#print axioms Family
#print axioms Family.P
#print axioms Family.continuous
#print axioms Family.self
#print axioms Family.idem
#print axioms Family.mono
#print axioms Family.bot
#print axioms Family.top
#print axioms cdf
#print axioms μ
#print axioms cdf_apply

end Family
end ADM.Gowdy.VolumeSpectral
