import GowdyVolumeConvexScalar
import GowdyVolumeConvexInvariant
import GowdyVolumePhaseBase
import GowdyVolumeAccelPacket

/-! # The comoving fibre action is affine or strictly convex

At nonzero scale, even a single affine interval forces global
affinity. This happens exactly on the invariant part of the kernel.
-/
noncomputable section
namespace ADM.Gowdy.VolumeConvex
open Filter Set VolumeProp
open ADM.Quantum.TorusUnitary
attribute [local instance] Path.realE
open VolumeAccel
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Model E} {T V : E →L[ℂ] E}


open VolumePhase (μ action action_deriv action_continuous)

theorem action_rate (A : Model E) (v : E) (k : ℝ) :
    deriv (action A v k) = μ A v k := funext fun b => (action_deriv A v k b).deriv

variable (h : Split A T V)
include h

theorem Split.μ_derivative (v : E) (k b : ℝ) :
    HasDerivAt (μ A v k)
      (2 * Real.exp (2*b) * mean V (U A k 0 b v) / k^2) b := by
  rw [← h.numerator_mean]
  exact (fibre_rate A k 0 b v (h.expansion.derivative b).differentiableAt).div_const (k^2)

theorem Split.μ_nonneg_deriv (v : E) (k b : ℝ) : 0 ≤ deriv (μ A v k) b := by
  rw [(h.μ_derivative v k b).deriv,← h.numerator_mean]
  exact div_nonneg (h.numerator_nonneg _ _) (sq_nonneg _)

theorem Split.μ_monotone (v : E) (k : ℝ) : Monotone (μ A v k) :=
  monotone_of_deriv_nonneg (fun t => (h.μ_derivative v k t).differentiableAt)
    (h.μ_nonneg_deriv v k)

theorem Split.action_convex (v : E) (k : ℝ) : ConvexOn ℝ univ (action A v k) := by
  have hd : Differentiable ℝ (action A v k) :=
    fun t => (action_deriv A v k t).differentiableAt
  refine convexOn_univ_of_deriv2_nonneg hd ?_ ?_
  · rw [action_rate]
    exact fun t => (h.μ_derivative v k t).differentiableAt
  · intro t
    change 0 ≤ deriv (deriv (action A v k)) t
    rw [action_rate]
    exact h.μ_nonneg_deriv v k t

theorem Split.μ_deriv_zero_iff (v : E) {k : ℝ} (hk : k ≠ 0) (b : ℝ) :
    deriv (μ A v k) b = 0 ↔ V (U A k 0 b v) = 0 := by
  have hp : 2 * Real.exp (2*b) ≠ 0 := by positivity
  rw [(h.μ_derivative v k b).deriv,div_eq_zero_iff,mul_eq_zero,
    or_iff_left (pow_ne_zero 2 hk),or_iff_right hp,mean_zero_iff h.V_sa h.V_pos]

theorem Split.action_flat_interval {v : E} {k l r : ℝ} (hk : k ≠ 0)
    (hlr : l < r) (he : ∀ t ∈ Ioo l r, deriv (deriv (action A v k)) t = 0) :
    v ∈ nullSpace T V := by
  rw [action_rate] at he
  exact h.null_of_interval hk hlr fun t ht => (h.μ_deriv_zero_iff v hk t).mp (he t ht)

theorem Split.action_affine {v : E} {k : ℝ} (hv : k = 0 ∨ v ∈ nullSpace T V) :
    AffineOn univ (action A v k) := by
  refine affine_univ_of_second_zero (fun t => (action_deriv A v k t).differentiableAt) ?_ ?_
  · rw [action_rate]
    exact fun t => (h.μ_derivative v k t).differentiableAt
  · intro t
    rw [action_rate]
    by_cases hk : k = 0
    · rw [(h.μ_derivative v k t).deriv,hk,zero_pow (by decide : 2 ≠ 0),div_zero]
    exact (h.μ_deriv_zero_iff v hk t).mpr
      (nullSpace_zero (h.evolve_null (hv.resolve_left hk) k 0 t))

theorem Split.action_affine_iff (v : E) (k : ℝ) {l r : ℝ} (hlr : l < r) :
    AffineOn (Icc l r) (action A v k) ↔ k = 0 ∨ v ∈ nullSpace T V := by
  refine ⟨fun hf => or_iff_not_imp_left.mpr fun hk => ?_,
    fun hv => (h.action_affine hv).mono (subset_univ _)⟩
  exact h.action_flat_interval hk hlr fun _ ht =>
    hf.second_zero (Icc_mem_nhds ht.1 ht.2)

theorem Split.action_strict {v : E} {k : ℝ} (hk : k ≠ 0) (hv : v ∉ nullSpace T V) :
    StrictConvexOn ℝ univ (action A v k) := by
  refine strict_of_no_flat_interval (fun t => (action_deriv A v k t).differentiableAt) ?_
    (fun _ _ hlr hz => hv (h.action_flat_interval hk hlr hz))
  rw [action_rate]
  exact h.μ_monotone v k

theorem Split.action_dichotomy (v : E) (k : ℝ) :
    AffineOn univ (action A v k) ∨ StrictConvexOn ℝ univ (action A v k) := by
  by_cases hz : k = 0 ∨ v ∈ nullSpace T V
  · exact Or.inl (h.action_affine hz)
  exact Or.inr (h.action_strict (not_or.mp hz).1 (not_or.mp hz).2)

#print axioms action_rate
#print axioms Split.μ_derivative
#print axioms Split.μ_nonneg_deriv
#print axioms Split.μ_monotone
#print axioms Split.action_convex
#print axioms Split.μ_deriv_zero_iff
#print axioms Split.action_flat_interval
#print axioms Split.action_affine
#print axioms Split.action_affine_iff
#print axioms Split.action_strict
#print axioms Split.action_dichotomy

end ADM.Gowdy.VolumeConvex
