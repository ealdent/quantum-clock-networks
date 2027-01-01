import GowdyVolumeOperatorFlow
import GowdyVolumeOperatorUnbounded
import GowdyVolumeUnitaryMove

/-! # The signed scale generator in the volume chart

These equivalences hold even for factors whose chart is only isometric.
In particular an arbitrary strong velocity is necessarily in the chart
range, and the input momentum graph determines it uniquely.
-/
noncomputable section
namespace ADM.Gowdy.VolumeOperator
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeFlow VolumeTrace VolumeCurrent
open ArealFree (W)
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open VolumeChart VolumeUnitary VolumeProp
variable [CompleteSpace E] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {A : Model E} (G : Factor A F) (c : ℝ) {x w : Kin E}

theorem chart_iff :
    TimesK x w ↔ HasDerivAt (fun t => chart G t x) ((-Complex.I) • chart G c w) c :=
  velocity_iff (chart G) c (neg_ne_zero.mpr Complex.I_ne_zero) (by rw [map_neg,Complex.conj_I])
    (fun _ _ h => velocity G c h)

theorem chart_graph_iff {y : Kin (Fibre E F)} :
    HasDerivAt (fun t => chart G t x) y c ↔
      ∃ w : Kin E, TimesK x w ∧ y = (-Complex.I) • chart G c w :=
  velocity_graph_iff (chart G) c (neg_ne_zero.mpr Complex.I_ne_zero)
    (by rw [map_neg,Complex.conj_I]) (fun _ _ h => velocity G c h)

theorem chart_domain :
    DifferentiableAt ℝ (fun t => chart G t x) c ↔ x ∈ (K E).domain :=
  differentiable_iff (chart G) c (neg_ne_zero.mpr Complex.I_ne_zero)
    (by rw [map_neg,Complex.conj_I]) (fun _ _ h => velocity G c h)

#print axioms chart_iff
#print axioms chart_graph_iff
#print axioms chart_domain

end ADM.Gowdy.VolumeOperator
