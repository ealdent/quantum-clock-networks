import Formal.ClockHiddenBitCofactor

/-!
The abstract block interface keeps the free energy scalar and
supplies the exact matrix action on eight coordinates. A single
nonzero vector at the last word is sufficient.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {F K : Operator X} {e t : ℝ}

open Spectrum
structure Block (F K P : Operator X) (e : ℝ) where
  put : Offset.Map Flags X
  free : ∀ f, Eigen F e (put f)
  rule : ∀ f, K (put f) = put (reduce 0 1 0 f)
  one : put lastWord ≠ 0
  yes : P (put lastWord) = put lastWord
  response : ∀ t, P (put (column t)) = (minor t:ℂ) • put lastWord

namespace Block
variable (D : Block F K P e)

def bright := D.put lastWord
def component (t : ℝ) := (slope t:ℂ)⁻¹ • D.put (column t)
def witness (t : ℝ) := -((slope t:ℂ)⁻¹) • D.put (tangent t)

omit [Fintype X] in
theorem response_at (t : ℝ) :
    P (D.component t) = (fraction t:ℂ) • D.bright := by
  rw [component,map_smul,D.response,smul_smul,fraction,Complex.ofReal_div,
    div_eq_mul_inv,mul_comm,bright]

omit [Fintype X] in
theorem eigen_at (u : p2 t = 0) : Eigen K t (D.component t) := by
  rw [Eigen,component,map_smul,D.rule,column_equation,u,Complex.ofReal_zero,zero_smul,
    sub_zero,map_smul,smul_comm]

omit [Fintype X] in
theorem remainder (p : slope t ≠ 0) :
    K (D.witness t) - (t:ℂ) • D.witness t = D.bright - D.component t := by
  rw [witness,map_smul,D.rule,tangent_equation,map_sub,map_add,map_smul,map_smul,
    smul_comm (t:ℂ),← smul_sub]
  rw [show ∀ x y z : X → ℂ, x+y-z-x=y-z by intros;abel,smul_sub,neg_smul,neg_smul,
    smul_smul,inv_mul_cancel₀ (by exact_mod_cast p),one_smul,component,bright]
  abel
end Block

end ClockNetwork.HiddenBit
