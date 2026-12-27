import Formal.ClockChallengeEnsemble

/-!
A reader may choose its reference, energy law and effect using a
finite classical label independent of the challenge. Charge the
average dimension, even if the label remains available for free.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n k : ℕ}

namespace Plan
variable (A : Plan H I) (L : Fin n → Link H P)
def dim (i : I) : ℝ := @Fintype.card (A.space i) (A.finite i)
def capacity := ∑ i, A.chance i * A.dim i
def err (i : I) :=
  letI := A.finite i
  (A.reader i).error L
def error := ∑ i, A.chance i * A.err L i

theorem dim_nn (i : I) : 0 ≤ A.dim i := Nat.cast_nonneg _
theorem cap_nn : 0 ≤ A.capacity :=
  sum_nonneg fun i _ => mul_nonneg (A.nonneg i) (A.dim_nn i)
theorem err_nn (u : 0 < n) (b : Sharp P) (i : I) : 0 ≤ A.err L i := by
  letI := A.finite i
  exact ((A.reader i).range_error L u b).1
theorem nn (u : 0 < n) (b : Sharp P) : 0 ≤ A.error L :=
  sum_nonneg fun i _ => mul_nonneg (A.nonneg i) (A.err_nn L u b i)

theorem expected (s : SymmetricOp H) (b : Sharp P) (g : Storage.independent L)
    (u : 0 < n) (e : n = 2*k) :
    charge L ≤ A.capacity * (A.error L)^k := by
  apply mix A.nonneg A.total A.dim_nn (A.err_nn L u b) (charge_pos L).le
  intro i
  letI := A.finite i
  exact (A.reader i).uniform_price L s b g u e

theorem lower (s : SymmetricOp H) (b : Sharp P) (g : Storage.independent L)
    (u : 0 < n) (e : n = 2*k) {ε : ℝ} (h : A.error L ≤ ε) :
    charge L ≤ A.capacity * ε^k :=
  (A.expected L s b g u e).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (A.nn L u b) h k) A.cap_nn)
end Plan

end ClockNetwork.Challenge
