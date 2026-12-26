import Formal.ClockWitnessMoments
import Formal.ClockWitnessColumns

/-!
Both representatives of a nonzero residue use the very same
memory vector. Their interference with an arbitrary memory
energy offset therefore cancels in the sum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (H : Operator Y) (e δ : ℝ) (v : Y → ℂ)

def cross := ∑ y, (v y * conj (miss H e v y)).re

theorem shifted_error (t : ℝ) :
    error H (e-t*δ) v =
      error H e v + t^2 * (δ^2 * weight v) + t * (2*δ*cross H e v) := by
  have a (y : Y) : miss H (e-t*δ) v y = (↑(t*δ):ℂ) * v y + miss H e v y := by
    simp only [miss,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub];ring
  simp only [error,weight,cross,mul_sum,← sum_add_distrib,a,Complex.normSq_add,map_mul,
    Complex.normSq_ofReal,mul_assoc (↑(t*δ):ℂ),Complex.re_ofReal_mul]
  exact sum_congr rfl fun i _ => by ring

theorem average_error (q : ZMod d) :
    ∑ i, error H (e - shift i (i-q) * δ) (amp d • v) =
      error H e v + δ^2 * (cost q * weight v) := by
  simp only [error_scale,amp_unit,shifted_error]
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,second,average,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have k : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp
  ring

end ClockNetwork.Witness
