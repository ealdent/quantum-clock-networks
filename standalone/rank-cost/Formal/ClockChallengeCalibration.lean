import Formal.ClockChallengePooling

/-!
The finite test is passed by any calibrated plan, even when the
user only checks the final, pooled probabilities.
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
variable (A : Plan H I)
def both (L : Link H P) (i : I) :=
  letI := A.finite i
  (A.reader i).pair L

theorem pair_le (L : Link H P) (b : Sharp P) {ε : ℝ} (e : A.accurate P ε) :
    ∑ i, A.chance i * A.both L i ≤ ε := by
  have a (i : I) : A.both L i = (A.part L.u P i + A.part L.v P i)/2 := rfl
  simp only [a,mul_div_assoc',← sum_div,mul_add,sum_add_distrib]
  obtain ⟨p,q⟩ := mass L
  linarith only [A.mistake L.u b p e,A.mistake L.v b q e]

variable (L : Fin n → Link H P)
theorem exchange : A.error L = uniform (fun j => ∑ i, A.chance i * A.both (L j) i) := by
  have a (i : I) : A.err L i = uniform (fun j => A.both (L j) i) := rfl
  simp only [error,a,uniform,mul_div_assoc',← sum_div,mul_sum]
  rw [sum_comm]

theorem test_le (u : 0 < n) (b : Sharp P) {ε : ℝ} (e : A.accurate P ε) :
    A.error L ≤ ε := by
  rw [exchange,uniform,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  simpa [mul_comm] using sum_le_sum (s:=univ) fun j _ => A.pair_le (L j) b e

theorem calibrated (s : SymmetricOp H) (b : Sharp P) (g : Storage.independent L)
    (u : 0 < n) (e : n = 2*k) {ε : ℝ} (h : A.accurate P ε) :
    charge L ≤ A.capacity * ε^k := A.lower L s b g u e (A.test_le L u b h)
end Plan

end ClockNetwork.Challenge
