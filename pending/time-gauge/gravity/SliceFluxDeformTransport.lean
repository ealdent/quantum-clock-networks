import SliceFluxDeformJoint

/-! # Flatness of spatially varying graph time on the entire common domain -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum
open Quantum.LatticeTT (Lattice freq)
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}


/-- The lapse-weighted data velocity, with an immaterial extension off
the open spacelike domain to make ordinary line derivatives available. -/
def rate (T N : R) (F : Data) : Data := N • inverseAt T (-curlOp F)

theorem rate_eq (h : Spacelike T) (N : R) (F : Data) : rate T N F = N • evolve h F := by
  rw [rate,inverseAt_eq h,evolve]

/-- Every R-linear test can read the gate derivative, in the joint
point-and-parameter topology which also differentiates periodic averages. -/
theorem evolve_variation (h : Spacelike T) (M : R) (F G : Data) (L : Data →ₗ[R] R) :
    Variation (fun s : ℝ => L (inverseAt (T+s • M) (-curlOp (F+s • G))))
      (L (solve h (pencil (normal M) (evolve h F) - curlOp G))) := by
  have hs (t : ℝ) (v : Data) : L (t • v) = t • L v := (L.restrictScalars ℝ).map_smul _ _
  intro x
  apply (inverse_cont h M L (pencil (normal M) (evolve h F) - curlOp G) x).congr
  filter_upwards [continuousAt_fst.tendsto.eventually (h.line M)] with y hy
  by_cases he : y.1=0
  · simp only [he,secant_zero,zero_smul,add_zero,inverseAt_eq h]
  rw [secant_eval _ _ _ he,inverseAt_eq hy,inverseAt_eq hy,zero_smul,zero_smul,add_zero,add_zero,inverseAt_eq h]
  change _ = (eval y.2 (L (evolve hy (F+y.1 • G))) - eval y.2 (L (evolve h F))) / y.1
  rw [evolve_secant h hy,map_add,hs,map_add,map_smul,smul_eq_mul,add_sub_cancel_left,
    mul_div_cancel_left₀ _ he]

theorem rate_variation (h : Spacelike T) (M N : R) (F G : Data) (L : Data →ₗ[R] R) :
    Variation (fun s : ℝ => L (rate (T+s • M) N (F+s • G)))
      (L (N • solve h (pencil (normal M) (evolve h F) - curlOp G))) := by
  simpa only [rate,map_smul,LinearMap.smul_apply] using evolve_variation h M F G (N • L)

/-- Differentiating the N-velocity with a parallel M-tangent. The
derivative of the tilted inverse cancels the spatial gradient of M. -/
theorem parallel_variation (h : Spacelike T) (M N : R) (F : Data) (L : Data →ₗ[R] R) :
    Variation (fun s : ℝ => L (rate (T+s • M) N (F+s • rate T M F)))
      (L ((N*M) • evolve h (evolve h F))) := by
  have hv := rate_variation h M N F (rate T M F) L
  rw [rate_eq h M] at hv ⊢
  rw [curl_mul,sub_add_eq_sub_sub,sub_self,zero_sub,
    ← smul_neg M (curlOp (evolve h F)),solve_mul,smul_smul] at hv
  exact hv

/-- The commutator of the two horizontal vector fields vanishes before
taking any radiative quotient. -/
theorem flatness (h : Spacelike T) (M N : R) (F : Data) (L : Data →ₗ[R] R) :
    Variation (fun s : ℝ => L (rate (T+s • M) N (F+s • rate T M F) -
      rate (T+s • N) M (F+s • rate T N F))) 0 := by
  have hv := (parallel_variation h M N F L).sub (parallel_variation h N M F L)
  rw [mul_comm N M,sub_self] at hv
  simpa only [map_sub] using hv

#print axioms evolve_variation
#print axioms parallel_variation
#print axioms flatness
end ADM.Slice.GraphFlux
