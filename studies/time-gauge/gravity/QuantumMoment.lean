import QuantumMomentEntry
import TorusQuantumModel
import BargmannNeutral

/-! # Joint kernel of the directly quantized torus constraints

The operator is formed on *all* occupation columns through degree `n`.
Its entries come from `momentKernel` before any projection to neutral states.
-/
noncomputable section
namespace ADM.Quantum.TorusQuantum
open TorusSpace Wheeler Bargmann Bargmann.Model ScaleQuantum
open LatticeCharge (Site)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 990000

variable {c : ℝ} (b : ScaleTT.Frame) (ρ : Width) (hc : c ≠ 0)
variable (S : Finset Site) (n : ℕ) (r : ℝ)

/-- Direct jet quantization, compressed only in total occupation degree. -/
def momentOp (j : I) :
    ScaleQuantum.State (FullBasis (Mode S) n) →L[ℂ] ScaleQuantum.State (FullBasis (Mode S) n) :=
  ScaleQuantum.hamiltonian fun p q => entry (momentKernel b ρ j) r p.val q.val

/-- The previously defined dimensionless charge is the direct moment
operator divided by minus ℏ. -/
theorem momentOp_eq (j : I) :
    momentOp b ρ S n r j = (-(b.hbar : ℂ)) • (model b ρ hc S).chargeOp n j := by
  rw [momentOp, chargeOp, chargeMultiplier, ← map_smul]
  apply congrArg ScaleQuantum.hamiltonian
  funext p q
  simp only [entry_moment, Pi.smul_apply, smul_eq_mul, ← Subtype.ext_iff]
  split <;> simp [model]

theorem momentOp_zero_iff (j : I) (x : ScaleQuantum.State (FullBasis (Mode S) n)) :
    momentOp b ρ S n r j x = 0 ↔ (model b ρ hc S).chargeOp n j x = 0 := by
  rw [momentOp_eq b ρ hc, ContinuousLinearMap.smul_apply, smul_eq_zero]
  simp [b.hbar_pos.ne']

/-- Equality of submodules on the full cutoff, at every real scale. -/
theorem moment_joint_kernel :
    (⨅ j : I, LinearMap.ker (momentOp b ρ S n r j).toLinearMap) =
      (model b ρ hc S).chargeKernel n := by
  refine Submodule.ext fun x => ?_
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    mem_chargeKernel]
  exact forall_congr' fun j => momentOp_zero_iff b ρ hc S n r j x

/-- On solutions of the full scale equation it suffices to impose the
three directly quantized residual constraints at any one chosen scale. -/
theorem physicalKernel_moment_iff (ψ : (model b ρ hc S).FullPhysical n) :
    ψ ∈ (model b ρ hc S).physicalKernel n ↔ ∀ j, momentOp b ρ S n r j (ψ r) = 0 := by
  rw [physicalKernel_at _ n r, ← moment_joint_kernel b ρ hc S n r]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/-- On arbitrary differentiable histories the full differential constraint
and the moment tests together characterize the neutral solutions uniquely. -/
theorem simultaneous_moment_iff (f : histories (FullBasis (Mode S) n) Set.univ) :
    (constraint (model b ρ hc S).rate ((model b ρ hc S).fullBlock n) Set.univ f = 0 ∧
      ∀ j, momentOp b ρ S n r j (f.val r) = 0) ↔
      ∃! φ : (model b ρ hc S).Physical n, ∀ t, (model b ρ hc S).zeroExtend n (φ t) = f.val t := by
  rw [← (model b ρ hc S).simultaneous_iff n r f]
  exact and_congr_right' (forall_congr' fun j => momentOp_zero_iff b ρ hc S n r j (f.val r))

#print axioms entry_moment
#print axioms momentOp_eq
#print axioms momentOp_zero_iff
#print axioms moment_joint_kernel
#print axioms physicalKernel_moment_iff
#print axioms simultaneous_moment_iff
end ADM.Quantum.TorusQuantum
