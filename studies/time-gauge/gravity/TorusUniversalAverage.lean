import TorusUniversalAxis

/-! # Reflection and subtraction of the reference energy at fixed spectators -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Universal
open TorusSpace Wheeler Filter Set
open AntiWick.Infinite (AllMode law)
open scoped InnerProductSpace
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open MeasureTheory
open AntiWick.Infinite.Quadrature (Y setY mirror scaleTest scaleTest_measurable scaleTest_zero
  scaleTest_bounded_mul measurable_Y measurable_setY mirror_law centered interval)

theorem weight_even (r y : ℝ) : weight r (-y) = weight r y := by
  rw [factor_weight,factor_weight,neg_sq]

theorem Y_self (i : AllMode) (z : Labels) : setY i z (Y i z) = z := by
  simp [setY,Y]

theorem mirror_Y (i : AllMode) (z : Labels) : Y i (mirror i z) = -Y i z := by
  simp [Y,mirror,setY]

variable (i : AllMode) (r : ℝ) {f : Labels → ℝ} (hf : Measurable f)

def avgWeight (i : AllMode) (r : ℝ) (f : Labels → ℝ) (z : Labels) :=
  weight r (Y i z) * f z

theorem reflect (hf : Measurable f) :
    (∫ z, avgWeight i r (fun w => f (mirror i w)) z ∂law AllMode) =
    ∫ z, avgWeight i r f z ∂law AllMode := by
  have hm : Measurable (avgWeight i r f) :=
    ((scaleTest_measurable _ _).comp (measurable_Y i)).mul hf
  have h := integral_map (μ:=law AllMode) (mirror_law i).measurable.aemeasurable hm.aestronglyMeasurable
  rw [(mirror_law i).map_eq] at h
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [avgWeight,mirror_Y,weight_even]

theorem at_constant (hf : Measurable f) (t : ℝ) :
    (∫ z, avgWeight i r (fun w => f (setY i w t)) z ∂law AllMode) = 0 :=
  centered i (scaleTest_measurable _ _) hf (scaleTest_zero _ _ i) t

#print axioms reflect
#print axioms at_constant

end ADM.Quantum.TorusAtlas.Clip.Universal
