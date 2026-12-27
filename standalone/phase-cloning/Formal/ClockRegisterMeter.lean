import Formal.ClockExpansion
import Formal.ClockMeterTrace

/-!
A complete physical measurement for any orthonormal family.
Read its vectors sharply. Distribute the orthogonal complement
uniformly over all labels. No outcome is discarded.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate

namespace Family
variable (B : Family (ZMod d) X)
variable (t : ZMod d) (u v w : X → ℂ)
def element (t : ZMod d) (u v : X → ℂ) :=
  dot u (B.vec t) * dot (B.vec t) v +
  (dot u v - dot (B.coefficients u) (B.coefficients v)) / (d:ℂ)

theorem symmetric_form : conj (B.element t u v) = B.element t v u := by
  simp only [element,map_add,map_sub,map_mul,map_div₀,map_natCast,dual]
  ring

theorem element_linear (a b : ℂ) :
    B.element t u (fun x => a*v x+b*w x) = a*B.element t u v + b*B.element t u w := by
  have k : B.coefficients (fun x => a*v x+b*w x) =
      fun i => a*B.coefficients v i+b*B.coefficients w i := by
    funext i; exact linear_dot ..
  rw [element,k,element,element,linear_dot,linear_dot,linear_dot]
  ring

theorem element_positive : 0 ≤ (B.element t u u).re := by
  have p : B.element t u u = (↑(Complex.normSq (dot u (B.vec t)) +
      (weight u - weight (B.coefficients u))/d):ℂ) := by
    rw [element,dot_self,dot_self,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_sub,
      Complex.ofReal_natCast,← Complex.mul_conj,dual]
  rw [p,Complex.ofReal_re]
  exact add_nonneg (Complex.normSq_nonneg _) (div_nonneg (sub_nonneg.mpr (B.bessel u))
    (Nat.cast_nonneg _))

theorem element_total : ∑ i, B.element i u v = dot u v := by
  have a : ∑ i, dot u (B.vec i) * dot (B.vec i) v = dot (B.coefficients u) (B.coefficients v) := by
    conv_rhs => rw [dot]
    simp only [coefficients,dual]
  simp only [element,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,ZMod.card,a,
    mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne d : (d:ℂ) ≠ 0)]
  ring

def detector : Meter d X where
  effect := B.element
  adjoint := B.symmetric_form
  linear := B.element_linear
  nonneg := B.element_positive
  total := B.element_total

theorem reads_expansion (a c : ZMod d → ℂ) :
    B.detector.effect t (expand B.vec a) (expand B.vec c) = conj (a t) * c t := by
  have h (z : ZMod d → ℂ) : B.coefficients (expand B.vec z) = z :=
    funext fun i => B.component z i
  change B.element t _ _ = _
  rw [element,← dual _ (expand B.vec a),component,component,h,h,coordinates,
    sub_self,zero_div,add_zero]

theorem reads_basis (i : ZMod d) :
    B.detector.effect t (B.vec i) (B.vec i) = if i = t then 1 else 0 := by
  have h : expand B.vec (Meter.ket i) = B.vec i := by
    funext x; simp [expand,Meter.ket]
  rw [← h,B.reads_expansion]
  by_cases e : i = t <;> simp [Meter.ket,e]

end Family

end ClockNetwork.Register
