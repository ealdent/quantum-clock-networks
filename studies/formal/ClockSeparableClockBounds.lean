import Formal.ClockSeparableClockEdges

/-!
The diagonal code mass limits each contrast. An additional
pair of bounds applies when the diagonal amplitudes have
sum of absolute values at most one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}

def size (w : Site → ℂ) := ∑ i, ‖w i‖
def amplitude (w : Site → ℂ) (j : Bool) := (2 : ℂ) * edges w j

theorem single (w : Site → ℂ) (j : Bool) : ‖amplitude w j‖ ≤ weight w := by
  have a : ∀ i k : Site, 2 * ‖conj (w i) * w k‖ ≤
      ‖w i‖^2 + ‖w k‖^2 := fun i k => by
    rw [norm_mul,RCLike.norm_conj]
    nlinarith [sq_nonneg (‖w i‖ - ‖w k‖)]
  cases j <;> simp only [amplitude,norm_mul,Complex.norm_ofNat,edges,if_true,
    Bool.false_eq_true,if_false,weight,Fintype.sum_prod_type,Fintype.sum_bool,
    Complex.normSq_eq_norm_sq]
  · linarith only [a (false,false) (true,false),a (false,true) (true,true),
      norm_add_le (conj (w (false,false))*w (true,false)) (conj (w (false,true))*w (true,true))]
  linarith only [a (false,false) (false,true),a (true,false) (true,true),
    norm_add_le (conj (w (false,false))*w (false,true)) (conj (w (true,false))*w (true,true))]

theorem square (w : Site → ℂ) :
    ‖amplitude w false‖ + ‖amplitude w true‖ ≤
      2 * (‖w (false,false)‖ + ‖w (true,true)‖) * (‖w (false,true)‖ + ‖w (true,false)‖) := by
  have a := norm_add_le (conj (w (false,false))*w (true,false))
    (conj (w (false,true))*w (true,true))
  have b := norm_add_le (conj (w (false,false))*w (false,true))
    (conj (w (true,false))*w (true,true))
  simp only [amplitude,norm_mul,Complex.norm_ofNat,edges,if_true,
    Bool.false_eq_true,if_false,RCLike.norm_conj] at a b ⊢
  linarith only [a,b]

theorem both {w : Site → ℂ} (h : size w ≤ 1) :
    ‖amplitude w false‖ + ‖amplitude w true‖ ≤ 1/2 ∧
    weight w + ‖amplitude w false‖ + ‖amplitude w true‖ ≤ 1 := by
  have g := pow_le_pow_left₀ (show 0 ≤ size w from sum_nonneg fun _ _ => norm_nonneg _) h 2
  simp only [size,weight,Fintype.sum_prod_type,Fintype.sum_bool,Complex.normSq_eq_norm_sq] at g ⊢
  have a := square w
  constructor
  · nlinarith only [a,g,sq_nonneg
      (‖w (false,false)‖ + ‖w (true,true)‖ - (‖w (false,true)‖ + ‖w (true,false)‖))]
  nlinarith only [a,g,mul_nonneg (norm_nonneg (w (false,false))) (norm_nonneg (w (true,true))),
    mul_nonneg (norm_nonneg (w (false,true))) (norm_nonneg (w (true,false)))]

end ClockNetwork.SeparableClock
