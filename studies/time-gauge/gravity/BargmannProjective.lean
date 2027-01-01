import BargmannSpeed

/-! # Phase-independent speed bounds from a detected transition -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open ScaleQuantum
namespace Model

variable (A : Model ι) {n : ℕ} {r : ℝ}

open scoped InnerProductSpace

theorem shifted_response_le (p : A.Basis n) (hp : p ≠ A.vacuum n) (r : ℝ) (z : ℂ) :
    A.response r p ≤ ‖A.velocity n r + z • ket (A.vacuum n)‖^2 := by
  have he := norm_inner_le_norm (𝕜 := ℂ) (ket p) (A.velocity n r + z • ket (A.vacuum n))
  rw [norm_ket,one_mul,inner_add_right,inner_smul_right,inner_ket,inner_ket,
    ket_apply,if_neg hp,mul_zero,add_zero] at he
  rw [A.response_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) he _

theorem transition_pos (p : A.Basis n) (hp : p ≠ A.vacuum n) (he : 0 < A.response r p) :
    ∀ᶠ t in 𝓝[≠] r, 0 < probability p (A.launch n r t) := by
  filter_upwards [(A.probability_limit r p hp).eventually (lt_mem_nhds he)] with t ht
  by_contra! h
  exact not_lt.mpr (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)) ht

#print axioms shifted_response_le
#print axioms transition_pos

end Model

end ADM.Quantum.Bargmann
