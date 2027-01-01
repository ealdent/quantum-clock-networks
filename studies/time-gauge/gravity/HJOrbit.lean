import HJHamilton
import HJScaleWave
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # An exact expanding or contracting homogeneous characteristic

All local constraints are imposed before selecting the unit-lapse
trajectory. Both Hamilton equations are identities of derivatives on
actual configuration tests, including directions out of the sector.
-/
noncomputable section
namespace ADM.Quantum.HJ.Flow
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

def hubble (c : ℝ) := -c/4
def size (c t : ℝ) := Real.exp (hubble c * t)
def logScale (c t : ℝ) := -c/2*t
def slice (c t : ℝ) := rescale (logScale c t) background
def piField (c t : ℝ) := momentumAt (slice c t) (phase c 0)

/-- One reference slice fixes the offset. -/
def reading (c : ℝ) (z : Q) :=
  Real.log (volume.val z / volume.val background) / (3 * hubble c)

variable (Λ c t : ℝ)

theorem size_pos : 0 < size c t := Real.exp_pos _
theorem size_deriv : HasDerivAt (size c) (hubble c * size c t) t := by
  rw [mul_comm]
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (hubble c)).exp

theorem ratio_volume : volume.val (slice c t) = size c t ^ 3 * volume.val background := by
  rw [slice, finite_weight _ _ volume_weight, size, ← Real.exp_nat_mul, logScale, hubble]
  push_cast
  ring_nf

theorem reads (hc : c ≠ 0) : reading c (slice c t) = t := by
  rw [reading, ratio_volume, mul_div_cancel_right₀ _ (show volume.val background ≠ 0 from
    volume_nonzero _), size, ← Real.exp_nat_mul, Real.log_exp, hubble]
  push_cast
  field_simp

theorem friedmann (h : 3*c^2/8 = 2*Λ) : hubble c ^ 2 = Λ/3 := by
  unfold hubble
  nlinarith

theorem no_corrections (n : ℕ) :
    (correction c n).val (slice c t) = 0 ∧
    momentumAt (slice c t) (correction c n) = 0 := by
  refine ⟨?_,scaled_critical _ _ _⟩
  rw [slice, correction_scaled, correction_zero, mul_zero]

theorem slice_constraints (h : 3*c^2/8 = 2*Λ) :
    (∀ N, energy Λ N (slice c t) (piField c t) = 0) ∧
    ∀ X, region.calculus.pair (piField c t) ((tangent X).X (slice c t)) = 0 :=
  ⟨constrained Λ c h _, spatial c _⟩

theorem slice_dilation : HasDerivAt (logScale c) (-c/2) t := by
  simpa only [logScale, mul_one] using (hasDerivAt_id' t).const_mul (-c/2)

theorem hamilton_q (a : Integrated) :
    HasDerivAt (fun r => a.val (slice c r))
      (region.calculus.pair (momentumAt (slice c t) a)
        (velocity Λ 1 (slice c t) (piField c t))) t := by
  rw [piField, speed, map_smul, smul_eq_mul, mul_comm]
  exact (dilation_deriv a (logScale c t) background).comp t (slice_dilation c t)

theorem momentum_path (a : Integrated) (s : ℝ) (z : Q) (w : Fields J) :
    HasDerivAt (fun r => region.calculus.pair (momentumAt (rescale r z) a) w)
      (region.calculus.pair (hessianAt (rescale s z) a (metricDilation.X (rescale s z))) w) s := by
  have hd : HasDerivAt (fun r => Real.exp (r-s)-1) 1 s := by
    simpa only [id_eq, sub_self, Real.exp_zero, one_mul] using
      (((hasDerivAt_id' s).sub_const s).exp.sub_const 1)
  have d := hessianAt_deriv (rescale s z) a (metricDilation.X (rescale s z)) w
  have h := d.comp_of_eq s hd (by rw [sub_self, Real.exp_zero, sub_self])
  rw [mul_one] at h
  apply h.congr_of_eventuallyEq
  exact (dilation_path s z).fun_comp (fun y => region.calculus.pair (momentumAt y a) w)

theorem hamilton_p (h : 3*c^2/8 = 2*Λ) (w : Fields J) :
    HasDerivAt (fun r => region.calculus.pair (piField c r) w)
      (force Λ 1 (slice c t) (piField c t) w) t := by
  have hz : momentumAt (slice c t) (onGraph Λ 1 (phase c 0)) = 0 := by
    rw [graph_cancel Λ c h]
    exact zero_stays _ _ (scale_curvature 1) curvature_stationary
  rw [piField, ← graph_force Λ 1 (phase c 0) (slice c t) hz, speed, map_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]
  exact (momentum_path (phase c 0) (logScale c t) background w).comp t (slice_dilation c t)

#print axioms ratio_volume
#print axioms reads
#print axioms friedmann
#print axioms no_corrections
#print axioms slice_constraints
#print axioms hamilton_q
#print axioms hamilton_p
end ADM.Quantum.HJ.Flow
