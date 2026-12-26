import Formal.ClockCloningSquares

/-!
The price from the stationary-clock proof appears after collecting
the row penalties. A nonnegative sum of squares gives a supporting
line for joint fidelity, with an explicit equality condition.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}

def totalPrice (d : ℕ) [NeZero d] (a : ℝ) := ∑ q : ZMod d, (Witness.price a q)⁻¹

theorem price_total (h : 0 ≤ a) : 0 < totalPrice d a :=
  sum_pos (fun q _ => inv_pos.mpr (price_pos h q)) univ_nonempty

omit [NeZero d] in
theorem cost_eq (a : ℝ) (q : ZMod d) :
    Witness.price a q + a = (d:ℝ)*(1+a)/Witness.count q := by
  rw [Witness.price,Witness.excess,Witness.capacity,inv_div]
  ring

namespace Piece
variable (A : Piece d)
def adjusted (a : ℝ) := (d:ℝ)*(1+a)*A.mass - a*A.first
def drift (a : ℝ) := (∑ q, A.total q) / ((totalPrice d a:ℝ):ℂ)
def slack (a : ℝ) (q : ZMod d) :=
  (d:ℝ)*(1+a)*A.waste q +
  Witness.price a q * Complex.normSq (A.total q - A.drift a / (Witness.price a q:ℂ))

theorem expansion (h : 0 ≤ a) (q : ZMod d) :
    A.slack a q =
      (d:ℝ)*(1+a)*weight (A.z q) - a * Complex.normSq (A.total q) +
      (Witness.price a q)⁻¹ * Complex.normSq (A.drift a) -
      2 * (A.total q * conj (A.drift a)).re := by
  rw [slack,A.squares,square _ _ (price_pos h q)]
  have z := congrArg (fun t => t * Complex.normSq (A.total q)) (cost_eq a q)
  dsimp only at z
  linear_combination z

theorem gap (h : 0 ≤ a) :
    ∑ q, A.slack a q = A.adjusted a - A.joint / totalPrice d a := by
  simp only [A.expansion h,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,
    ← Complex.re_sum]
  have k := quotient (∑ q, A.total q) (price_total (d:=d) h)
  have z : ((∑ q, A.total q) * conj (A.drift a)).re = A.joint / totalPrice d a := by
    rw [drift,pairing,Complex.mul_conj,Complex.ofReal_re,joint]
  change A.adjusted a + totalPrice d a * Complex.normSq (A.drift a) -
    2 * ((∑ q, A.total q)*conj (A.drift a)).re = _
  rw [z,show totalPrice d a * Complex.normSq (A.drift a) = A.joint / totalPrice d a from k]
  ring

theorem slack_nn (h : 0 ≤ a) (q : ZMod d) : 0 ≤ A.slack a q :=
  add_nonneg (mul_nonneg (by positivity) (A.waste_nn _))
    (mul_nonneg (price_pos h _).le (Complex.normSq_nonneg _))

theorem support (h : 0 ≤ a) : A.joint ≤ A.adjusted a * totalPrice d a := by
  rw [← div_le_iff₀ (price_total h),← sub_nonneg,← A.gap h]
  exact sum_nonneg fun _ _ => A.slack_nn h _

end Piece

end ClockNetwork.Cloning
