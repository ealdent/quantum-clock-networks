import Formal.ClockBinaryStatesRoots

/-!
Charge the expected size of a reference chosen independently
of the preparation. Passing to the square root before applying
the product inequality removes any parity requirement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryStates
open Readout Resonance Register Offset Apparatus Grouped

open Challenge Storage
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}
variable (L : Fin n → Link H P)

theorem expected (A : Plan H I) (s : SymmetricOp H) (b : Sharp P)
    (g : Storage.independent L) (p : 0 < n) :
    charge L ≤ A.capacity * (Real.sqrt (error L A))^n := by
  rw [identical L (prior_pos L s p g)]
  have r (i : I) : charge L ≤ A.dim i * (Real.sqrt (A.err L i))^n := by
    letI := A.finite i
    exact price L (A.reader i) s b g p
  have h := Challenge.mix A.nonneg A.total A.dim_nn
    (fun i => Real.sqrt_nonneg (A.err L i)) (charge_pos L).le r
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun i _ => mul_nonneg (A.nonneg i) (Real.sqrt_nonneg _))
    (root_average A.nonneg A.total (A.err_nn L p b)) n) A.cap_nn)

theorem no_perfect (A : Plan H I) (s : SymmetricOp H) (b : Sharp P)
    (g : Storage.independent L) (p : 0 < n) : 0 < error L A := by
  have h := expected L A s b g p
  by_contra! d
  rw [Real.sqrt_eq_zero_of_nonpos d,zero_pow p.ne',mul_zero] at h
  exact (charge_pos L).not_ge h

theorem trained (A : Plan H I) (s : SymmetricOp H) (b : Sharp P)
    (g : Storage.independent L) (p : 0 < n) {ε : ℝ} (z : A.accurate P ε) :
    error L A ≤ ε := by
  rw [identical L (prior_pos L s p g)]
  exact A.test_le L p b z

end ClockNetwork.BinaryStates
