import BargmannDetector

/-! # A measurable lower bound on instantaneous Hilbert speed -/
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

def launch (n : ℕ) (r t : ℝ) := A.U n t r (ket (A.vacuum n))

def velocity (n : ℕ) (r : ℝ) := generator A.rate (A.block n r) (ket (A.vacuum n))

theorem launch_at (n : ℕ) (r : ℝ) : A.launch n r r = ket (A.vacuum n) :=
  (A.window n).U_self A.rate (mem_univ r) _

theorem launch_norm (n : ℕ) (r t : ℝ) : ‖A.launch n r t‖ = 1 :=
  ((A.U n t r).norm_map _).trans (norm_ket _)

theorem launch_deriv (n : ℕ) (r : ℝ) : HasDerivAt (A.launch n r) (A.velocity n r) r := by
  have h := (A.window n).hasDerivAt A.rate (mem_univ r) (mem_univ r) (ket (A.vacuum n))
  rw [(A.window n).U_self A.rate (mem_univ r)] at h
  exact h

theorem response_eq (r : ℝ) (p : A.Basis n) : A.response r p = ‖A.velocity n r p‖^2 := by
  rw [response,velocity,generator_ket,norm_mul,norm_mul,norm_neg,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem response_le (r : ℝ) (p : A.Basis n) : A.response r p ≤ ‖A.velocity n r‖^2 := by
  rw [response_eq,← inner_ket p (A.velocity n r)]
  have he := norm_inner_le_norm (𝕜 := ℂ) (ket p) (A.velocity n r)
  rw [norm_ket,one_mul] at he
  exact pow_le_pow_left₀ (norm_nonneg _) he _

#print axioms launch_deriv
#print axioms response_le

end Model

end ADM.Quantum.Bargmann
