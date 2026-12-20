import Formal.ClockChallengeMean

/-!
Uniform sampling of n gaps gives a single mean loss. When n = 2k,
the product of n square roots is bounded by this loss to power k.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n k : ℕ}

def uniform (f : Fin n → ℝ) := (∑ j, f j)/(n:ℝ)
theorem flat (u : 0 < n) (e : n = 2*k) (f : Fin n → ℝ) (a : ∀ j, 0 ≤ f j) :
    (∏ j, Real.sqrt (f j)) ≤ (uniform f)^k := by
  have h : 0 ≤ uniform f := div_nonneg (sum_nonneg fun j _ => a j) (by positivity)
  apply le_of_sq_le_sq _ (pow_nonneg h k)
  rw [← prod_pow,← pow_mul,mul_comm k,← e]
  refine le_trans (le_of_eq ?_) (arithmetic u a)
  exact prod_congr rfl fun i _ => Real.sq_sqrt (a i)

namespace Reader
variable (D : Reader H Y) (L : Fin n → Link H P)
def error := uniform fun j => D.pair (L j)

theorem max_error (h : 0 < n) {ε : ℝ} (b : ∀ j, D.pair (L j) ≤ ε) :
    D.error L ≤ ε := by
  unfold error uniform
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).2
  simpa [mul_comm] using sum_le_sum (s:=univ) fun i _ => b i

theorem range_error (h : 0 < n) (b : Sharp P) : D.error L ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (sum_nonneg fun j _ => (D.pair_iv (L j) b).1) (by positivity),
    D.max_error L h fun j => (D.pair_iv (L j) b).2⟩

theorem trained (h : 0 < n) (b : Sharp P) {ε : ℝ} (e : accurate P D.r D.T ε) :
    D.error L ≤ ε := D.max_error L h fun j => D.pair_le (L j) b e
end Reader

end ClockNetwork.Challenge
