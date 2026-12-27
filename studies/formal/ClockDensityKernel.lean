import Formal.ClockDensityPeak

/-!
Expand a product of powers of pairwise midpoints with the target
phases. Each frequency is indexed by the finite integer box used
in the storage obstruction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {Y : Type} [Fintype Y] {ω : Y → ℝ}
open scoped ComplexConjugate

def mid (z w : ℂ) := (w+z)/2

def factor (n : ℕ) (z : ℂ) (i : Fin (n+1)) :=
  z^(n-i.val) * (n.choose i.val:ℂ) / 2^n

theorem single (n : ℕ) (z w : ℂ) :
    mid z w ^ n = ∑ i : Fin (n+1), factor n z i * w^i.val := by
  rw [mid,div_pow,add_pow,sum_div,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  unfold factor
  ring

def amplitude (ω : Y → ℝ) (z : Y → ℂ) (t : ℝ) :=
  ∏ i, mid (z i) (rotation (ω i) t)

def coefficient (n : ℕ) (z : Y → ℂ) (k : Box Y n) :=
  ∏ i, factor n (z i) (k i)

theorem expansion (n : ℕ) (ω : Y → ℝ) (z : Y → ℂ) (t : ℝ) :
    amplitude ω z t ^ n = wave (move ω n) (coefficient n z) t := by
  unfold amplitude
  rw [← prod_pow]
  simp_rw [single]
  rw [Fintype.prod_sum]
  unfold wave
  apply sum_congr rfl
  intro k _
  rw [prod_mul_distrib]
  change coefficient n z k * _ = _
  unfold Storage.move
  rw [sum]
  congr 1
  exact prod_congr rfl fun i _ => power _ _ _

end ClockNetwork.Density
