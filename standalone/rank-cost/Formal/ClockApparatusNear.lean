import Formal.ClockApparatusDiagonal

/-!
Any detector approaching the optimal probability on the
coherent packets must also approach perfect classification
on the rotated orthogonal directions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

open Flag
open scoped ComplexConjugate

variable (Q : Meter d (Window d)) (i : ZMod d)
variable (u v : Window d → ℂ)

theorem weighted (c : ℝ) (h : 0 ≤ c) :
    Flag.expect Q i (fun x => (1:ℂ)*u x + (c:ℂ)*v x) ≤
      (1+c)*Flag.expect Q i u + c*(1+c)*Flag.expect Q i v := by
  have w := mul_nonneg h (Q.nonneg i (fun x => (1:ℂ)*u x+(-1:ℂ)*v x))
  unfold Flag.expect
  rw [Q.left,Q.linear,Q.linear] at w ⊢
  simp only [map_one,map_neg,Complex.conj_ofReal,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
    Complex.neg_re,Complex.neg_im] at w ⊢
  linarith only [w]

variable (η : ℝ)
theorem pointwise :
    Flag.expect Q i (tag η i) ≤ meanLength d η * Flag.expect Q i (rotated η i) +
      correction d η * meanLength d η * Flag.expect Q i (diagonal d η) := by
  rw [split_tag,mean_decomp]
  exact weighted Q i _ _ _ (correction_nn d η)

theorem stability :
    meanLength d η * (d - Witness.score Q (rotated η)) ≤
      d * meanLength d η ^ 2 - Witness.score Q (tag η) := by
  have w := sum_le_sum (s:=univ) fun i _ => pointwise Q i η
  have t : ∑ i, Flag.expect Q i (diagonal d η) = (d:ℝ) := by
    simp only [Flag.expect,← Complex.re_sum,Q.total,diagonal_mass,Complex.natCast_re]
  rw [sum_add_distrib,← mul_sum,← mul_sum,t] at w
  change Witness.score Q (tag η) ≤ meanLength d η * Witness.score Q (rotated η) +
    correction d η * meanLength d η * d at w
  rw [mean_decomp] at w ⊢
  linarith only [w]

end ClockNetwork.Apparatus
