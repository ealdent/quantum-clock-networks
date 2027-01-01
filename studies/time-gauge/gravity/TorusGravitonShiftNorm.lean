import TorusGravitonShiftBase

/-! # The truncated pair shift is a partial isometry on the neutral Hilbert space -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral vacuum Space)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 650000
variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {ε : ℝ}

theorem match_bands (i : Site) (N : ℕ) (a b c : ℕ → ℕ) (hb : Function.Injective b) :
    (∑ n ∈ Finset.range N, restricted i (a n) (b n)) *
      (∑ m ∈ Finset.range N, restricted i (b m) (c m)) =
      ∑ n ∈ Finset.range N, restricted i (a n) (c n) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mul_sum,Finset.sum_eq_single_of_mem n hn,restricted_mul,if_pos rfl]
  intro m _ h
  rw [restricted_mul,if_neg (fun e => h (hb e.symm))]

def inputBand (i : Site) (N : ℕ) : End :=
  ∑ n ∈ Finset.range N, restricted i (n+1) (n+1)

theorem down_input (i : Site) (N : ℕ) : (down i N).adjoint * down i N = inputBand i N := by
  rw [down_adjoint]
  exact match_bands i N Nat.succ id Nat.succ Function.injective_id

theorem down_output (i : Site) (N : ℕ) :
    down i N * (down i N).adjoint = ∑ n ∈ Finset.range N, restricted i n n := by
  rw [down_adjoint]
  exact match_bands i N id Nat.succ id Nat.succ_injective

theorem down_partial (i : Site) (N : ℕ) :
    down i N * (down i N).adjoint * down i N = down i N := by
  rw [mul_assoc,down_input]
  exact match_bands i N id Nat.succ Nat.succ Nat.succ_injective

theorem input_projection (i : Site) (N : ℕ) :
    (inputBand i N).adjoint * inputBand i N = inputBand i N := by
  have he : (inputBand i N).adjoint = inputBand i N := by
    simp only [inputBand,map_sum,restricted_adjoint]
  rw [he]
  exact match_bands i N Nat.succ Nat.succ Nat.succ Nat.succ_injective

theorem down_norm (i : Site) (N : ℕ) : ‖down i N‖ ≤ 1 := by
  have hn (B : End) : ‖B.adjoint * B‖ = ‖B‖ * ‖B‖ :=
    ContinuousLinearMap.norm_adjoint_comp_self B
  have hP := hn (inputBand i N)
  have hD := hn (down i N)
  rw [input_projection] at hP
  rw [down_input] at hD
  have hb : ‖inputBand i N‖ ≤ 1 := by nlinarith only [hP]
  nlinarith only [hb,hD]

#print axioms match_bands
#print axioms down_input
#print axioms down_output
#print axioms down_partial
#print axioms down_norm

end ADM.Quantum.Osgood.Pair
