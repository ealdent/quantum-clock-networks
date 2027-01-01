import SliceFamilyDerivativeCompact

/-! # Operator-norm smoothness of the actual spacetime entries for a segment -/
noncomputable section
namespace ADM.Slice.Family
open Filter Set Pair Shift
open scoped Topology ContDiff BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
variable {s c a T ε : ℝ} {u : Atlas s c} {γ : ℝ → Quantum.TorusAtlas.State}
variable (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T)
  (x : X) (i j : TiltIndex)

/-- Upper entries are evaluated on the actual common frame. -/
theorem smooth_upper :
    ContDiff ℝ ∞ (fun t => tiltMatrix (spacetime b q hT t x) i j) := by
  simp only [spacetime,field,Fiber.inverse_entry,Fiber.entry_multiplier]
  let f := fun z : ℝ × ℝ =>
    Dual.scalar (frames b q hT z.1) (z.2,x) (tiltAxis i) (tiltAxis j)
  have hf : ContDiff ℝ ∞ f :=
    (((frames_scalar_smooth b q hT).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).clm_apply
        contDiff_const).clm_apply contDiff_const
  apply Sampled.smooth (band_compact T) (index T) (index_continuous T) (index_mem hT)
    hf (fun t => Fiber.symbol _ (upper_bounds b q hT x) t i j)
  intro t r
  simp only [Fiber.symbol_apply,upper,commonFrame,
    restrict_scalar (frames_open b q hT) (band_compact T) (parameter hT r).property
      (common_covered b q hT (parameter hT r) (t,x))]
  rfl

theorem smooth_lower :
    ContDiff ℝ ∞ (fun t => tensor b q hT t x i j) := by
  let f := fun z : ℝ × ℝ =>
    (frames b q hT z.1).g (z.2,x) (tiltAxis i) (tiltAxis j)
  have hf : ContDiff ℝ ∞ f :=
    (((frames_g_smooth b q hT).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).clm_apply
        contDiff_const).clm_apply contDiff_const
  exact Sampled.smooth (band_compact T) (index T) (index_continuous T) (index_mem hT)
    hf (fun t => Fiber.symbol _ (lower_bounds b q hT x) t i j) (fun _ _ => rfl)

theorem deriv_upper (t : ℝ) :
    DifferentiableAt ℝ (fun r => tiltMatrix (spacetime b q hT r x) i j) t :=
  (contDiff_infty_iff_deriv.mp (smooth_upper b q hT x i j)).1 t

theorem deriv_lower (t : ℝ) :
    DifferentiableAt ℝ (fun r => tensor b q hT r x i j) t :=
  (contDiff_infty_iff_deriv.mp (smooth_lower b q hT x i j)).1 t

#print axioms smooth_upper
#print axioms smooth_lower
#print axioms deriv_upper
#print axioms deriv_lower
end ADM.Slice.Family
