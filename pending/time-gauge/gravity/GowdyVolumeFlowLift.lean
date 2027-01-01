import GowdyArealFourier
import GowdyArealWindow
import TorusUnitaryBase

/-! # Bounded radiation operators in the signed-scale and Fourier representations -/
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

abbrev Lift (C : E →L[ℂ] E) : Kin E →L[ℂ] Kin E := C.compLpL 2 volume

variable (C : E →L[ℂ] E) {S : Set ℝ}

theorem lift_ae (z : Kin E) : ⇑(Lift C z) =ᵐ[volume] fun r => C (z r) :=
  C.coeFn_compLpL z

theorem lift_shift (d : ℝ) (z : Kin E) : Lift C (shift d z) = shift d (Lift C z) := by
  apply Lp.ext
  filter_upwards [lift_ae C (shift d z),shift_ae d (Lift C z),shift_ae d z,
    (measurePreserving_sub_right volume d).quasiMeasurePreserving.ae (lift_ae C z)]
    with r ha hb hc hd
  rw [ha,hb,hc,hd]

theorem lift_event (hS : MeasurableSet S) (z : Kin E) :
    Lift C (event hS z) = event hS (Lift C z) := by
  apply Lp.ext
  filter_upwards [lift_ae C (event hS z),event_ae hS z,event_ae hS (Lift C z),lift_ae C z]
    with r ha hb hc hd
  rw [ha,hb,hc]
  by_cases h : r ∈ S <;> simp [h,hd]

theorem lift_tensor (f : Weyl.H) (x : E) :
    Lift C (ArealFourier.tensor f x) = ArealFourier.tensor f (C x) := by
  apply Lp.ext
  filter_upwards [lift_ae C (ArealFourier.tensor f x),
    ArealFourier.tensor_ae f (C x),ArealFourier.tensor_ae f x] with r ha hb hc
  rw [ha,hb,hc,map_smul]

variable [CompleteSpace E]

theorem lift_fourier (z : Kin E) :
    Lift C (ArealFourier.fourier z) = ArealFourier.fourier (Lift C z) := by
  refine ArealFourier.tensor_induction (fun y =>
    Lift C (ArealFourier.fourier y) = ArealFourier.fourier (Lift C y))
    (isClosed_eq ((Lift C).continuous.comp ArealFourier.fourier.continuous)
      (ArealFourier.fourier.continuous.comp (Lift C).continuous)) ?_ ?_ z
  · intro x y hx hy
    simp only [map_add,hx,hy]
  · intro f x
    rw [ArealFourier.fourier_tensor,lift_tensor,lift_tensor,ArealFourier.fourier_tensor]

theorem lift_symmetric (hC : IsSelfAdjoint C) (x y : Kin E) :
    ⟪Lift C x,y⟫_ℂ = ⟪x,Lift C y⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lift_ae C x,lift_ae C y] with r hx hy
  rw [hx,hy]
  exact hC.isSymmetric _ _

#print axioms lift_ae
#print axioms lift_shift
#print axioms lift_event
#print axioms lift_tensor
#print axioms lift_fourier
#print axioms lift_symmetric

end ADM.Gowdy.VolumeFlow
