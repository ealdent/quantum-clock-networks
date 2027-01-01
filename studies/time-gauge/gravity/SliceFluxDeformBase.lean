import SliceFluxMove
import PeriodicJet

/-! # Arbitrary smooth lapse and the graph curl product rule -/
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


theorem grad_mul (i : I) (N : R) (F : Data) :
    grad i (N • F) = chart.d i N • F + N • grad i F := by
  apply Prod.ext <;> funext j k <;> simp [grad,dT,Derivation.leibniz,smul_eq_mul] <;> ring

theorem sum_pencil (v : Vec R) (F : Data) :
    ∑ i, v i • K i F = pencil v F := by
  rw [Fin.sum_univ_three]
  apply Prod.ext <;> funext j k <;> fin_cases j <;>
    simp [K,pencil_apply,cross,axisR,smul_eq_mul] <;> ring

theorem curl_mul (N : R) (F : Data) :
    curlOp (N • F) = pencil (normal N) F + N • curlOp F := by
  simp only [curlOp,map_smul,grad_mul,Finset.sum_add_distrib,← Finset.smul_sum]
  rw [← sum_pencil]
  rfl

theorem pencil_line (T N : R) (s : ℝ) (F : Data) :
    pencil (normal (T+s • N)) F = pencil (normal T) F + s • pencil (normal N) F := by
  simp only [← sum_pencil,normal,map_add,Derivation.map_smul,add_smul,smul_assoc,
    Finset.sum_add_distrib,Finset.smul_sum]

theorem gate_line (T N : R) (s : ℝ) (F : Data) :
    gate (T+s • N) F = gate T F - s • pencil (normal N) F := by
  rw [gate_apply,pencil_line,gate_apply,sub_add_eq_sub_sub]

theorem dot_line (T N : R) (F G : Data) (s : ℝ) :
    dot (gate (T+s • N) F) G = dot (gate T F) G + s • (-dot (pencil (normal N) F) G) := by
  rw [gate_line,dot_sub,smul_neg,← sub_eq_add_neg]
  have hs := ((left G).restrictScalars ℝ).map_smul s (pencil (normal N) F)
  exact congrArg (fun z => dot (gate T F) G - z) hs

theorem flux_product (h : Spacelike T) (N : R) (F G : Data) :
    flux T (evolve h (N • F)) G =
      flux T (N • evolve h F) G - avg (dot (pencil (normal N) F) G) := by
  simp only [flux,density_gate,evolve,map_smul,gate_solve h,curl_mul]
  rw [← map_sub,← dot_sub,smul_neg,neg_add_rev,← sub_eq_add_neg]

#print axioms curl_mul
#print axioms gate_line
#print axioms flux_product
end ADM.Slice.GraphFlux
