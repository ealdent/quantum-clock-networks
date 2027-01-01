import SliceFluxDeformBase

/-! # Exact perturbation of the graph inverse on both tensor blocks -/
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


theorem gate_injective (h : Spacelike T) : Function.Injective (gate T) := by
  intro F G he
  have hg : gate T (F-G) = 0 := by rw [map_sub,he,sub_self]
  have hp : pencil (normal T) (F-G) = F-G := (sub_eq_zero.mp hg).symm
  have hc := pencil_cube (normal T) (F-G)
  simp only [hp] at hc
  have hz : (1 - mag (normal T)) • (F-G) = 0 := by
    have e := sub_smul (1:R) (mag (normal T)) (F-G)
    rw [one_smul] at e
    exact e.trans (sub_eq_zero.mpr hc)
  have hv := congrArg (fun Z : Data => margin h • Z) hz
  simp only [smul_zero,smul_smul,mul_comm (margin h),margin_exact,one_smul] at hv
  exact sub_eq_zero.mp hv

theorem solve_gate (h : Spacelike T) (F : Data) : solve h (gate T F) = F :=
  gate_injective h (gate_solve _ _)

theorem solve_mul (h : Spacelike T) (N : R) (F : Data) :
    solve h (N • F) = N • solve h F := by
  apply gate_injective h
  rw [gate_solve,map_smul,gate_solve]

theorem gate_evolve (h : Spacelike T) (F : Data) : gate T (evolve h F) = -curlOp F :=
  gate_solve _ _

theorem curl_line (F G : Data) (s : ℝ) :
    curlOp (F+s • G) = curlOp F + s • curlOp G := by
  have hg (i : I) (a b : Data) : grad i (a+s • b) = grad i a + s • grad i b := by
    apply Prod.ext <;> funext j l <;> simp [grad,dT]
  have hk (i : I) : K i (s • G) = s • K i G :=
    ((K i).restrictScalars ℝ).map_smul s G
  simp only [curlOp,map_add,hk,hg,Finset.sum_add_distrib,Finset.smul_sum]

variable {N : R} {s : ℝ}

/-- The perturbation formula is exact at every admissible step size. -/
theorem evolve_secant (h : Spacelike T) (k : Spacelike (T+s • N)) (F G : Data) :
    evolve k (F+s • G) = evolve h F +
      s • solve k (pencil (normal N) (evolve h F) - curlOp G) := by
  apply gate_injective k
  have hs (v : Data) : gate (T+s • N) (s • v) = s • gate (T+s • N) v :=
    ((gate (T+s • N)).restrictScalars ℝ).map_smul s v
  rw [gate_evolve k,curl_line,map_add,hs,gate_solve,gate_line,gate_evolve h,smul_sub]
  abel

/-- Parallel first jet gives precisely the second normal jet. -/
theorem parallel_secant (h : Spacelike T) (k : Spacelike (T+s • N)) (F : Data) :
    evolve k (F+s • (N • evolve h F)) = evolve h F + s • (N • evolve k (evolve h F)) := by
  rw [evolve_secant h k,curl_mul,sub_add_eq_sub_sub,sub_self,zero_sub,← smul_neg N (curlOp (evolve h F)),solve_mul]
  rfl

#print axioms gate_injective
#print axioms solve_gate
#print axioms evolve_secant
#print axioms parallel_secant
end ADM.Slice.GraphFlux
