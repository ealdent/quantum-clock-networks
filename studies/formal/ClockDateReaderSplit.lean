import Formal.ClockDateReaderUniform

/-!
For a binary effect, split the overlap amplitude into one missed component and one false-positive component. Use the squared norm bound on both.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateReader
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}


theorem split (g : Effect T) (u v : Z → ℂ) :
    Complex.normSq (dot u v) ≤ 2 *
      (Complex.normSq (dot (u-T u) v) + Complex.normSq (dot (T v) u)) := by
  let a := dot (u-T u) v
  let b := conj (dot (T v) u)
  have e : dot u v = a+b := by
    rw [show b = dot u (T v) from (BinaryPurity.reversed (T v) u).symm]
    dsimp only [a]
    rw [dot_sub_l,g.herm,sub_add_cancel]
  have z : Complex.normSq b = Complex.normSq (dot (T v) u) := Complex.normSq_conj _
  rw [e,← z,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  have t := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  change _ ≤ 2*(‖a‖^2+‖b‖^2)
  linarith only [t,sq_nonneg (‖a‖-‖b‖)]

theorem rows (g : Effect T) (u v : Z → Z → ℂ)
    (p : 0 ≤ c) (a : Ceiling c ρ) (b : Ceiling c σ)
    (h : ρ = ∑ k, ray (u k)) (k : σ = ∑ l, ray (v l)) :
    c*(ρ*σ).trace.re ≤ 2 * ((∑ i, weight (u i - T (u i))) + ∑ j, weight (T (v j))) := by
  have z := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => split g (u i) (v j)
  have e := sum_le_sum (s:=univ) (fun i _ => controls b (u i-T (u i)) v k)
  have f := sum_le_sum (s:=univ) (fun j _ => controls a (T (v j)) u h)
  simp only [sum_add_distrib,← mul_sum] at z e f
  rw [sum_comm (f:=fun j i => Complex.normSq (dot (T (v j)) (u i)))] at f
  have x : (ρ*σ).trace.re = ∑ i, ∑ j, Complex.normSq (dot (u i) (v j)) := by
    rw [h,k,sum_mul]
    simp only [mul_sum,Matrix.trace_sum,BinaryPurity.trace_product,
      Complex.re_sum,Complex.ofReal_re]
  rw [x]
  linarith only [mul_le_mul_of_nonneg_left z p,e,f]

end ClockNetwork.DateReader
