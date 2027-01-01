import SliceDirectCorrectionBase
import SliceDirectPlotBound

/-! # A smooth family of periodic graphs through a fixed event -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Direct
open Pair Shift Symbol
open scoped BoundedContinuousFunction Classical
variable {b : Bundle} {h : ℝ} {x : X} {R : Surface} {F : X → ℝ}
  {A : Surface → Op H} {B : Channel → Surface → Op H}
  {G : X → Fiber.Coeff}


def tip (t : ℝ) (x p : X) : X → ℝ := slopeTime x x 0 t (t,0,p)

theorem tip_zero (t : ℝ) (x : X) : slopeGraph (tip t x 0) = horizontal t := by
  rw [tip,slopeTime_zero]
  rfl

theorem tip_at (t : ℝ) (x p : X) : tip t x p x = t := slopeTime_right _ _ _ _ _

theorem tip_slope (t : ℝ) (x p : X) : slope (tip t x p) x = p :=
  slope_eq (slopeTime_fderiv_right x x 0 t (t,0,p))

theorem tip_plot (t : ℝ) (x : X) (S : Finset X) :
    Plot S (fun p => slopeGraph (tip t x p)) (0:X) := by
  have hu : ContDiff ℝ ∞ (fun z : X × X =>
      (((t,(0:X),z.1),z.2) : (ℝ × X × X) × X)) :=
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_fst)).prodMk contDiff_snd
  have hv : ContDiff ℝ ∞ (Function.uncurry (fun p => slopeGraph (tip t x p))) :=
    ((slopeTime_joint x x 0 t).comp hu).prodMk contDiff_snd
  exact fun _ _ => Eventually.of_forall fun _ => hv.contDiffAt

theorem Correction.constants (hc : Correction b h A B) (x : X) (k : Channel) :
    (∀ ψ : H, (fun R => A R ψ) ∈ full b {x}) ∧
    (∀ ψ : H, (fun R => B k R ψ) ∈ full b {x}) := by
  obtain ⟨U,W,hu,hw,_⟩ := hc x k
  exact ⟨on_constants hu,on_constants hw⟩

#print axioms tip_zero
#print axioms tip_at
#print axioms tip_slope
#print axioms tip_plot
#print axioms Correction.constants

end Direct

end ADM.Slice
