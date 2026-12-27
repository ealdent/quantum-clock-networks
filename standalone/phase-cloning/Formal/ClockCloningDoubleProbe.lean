import Formal.ClockCloningPositiveOverlap

/-!
Use the conjugates of the two shift amplitudes as the input on the two middle levels. This makes the interference term nonnegative regardless of relative phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

namespace Single
open Unique Operational

def superpose (i l : ZMod d) (z w : ℂ) : Row d := fun x =>
  (if x = i then conj z else 0) + if x = l then conj w else 0

theorem test_weight {i l : ZMod d} (v : i ≠ l) (z w : ℂ) :
    weight (superpose i l z w) = Complex.normSq z + Complex.normSq w := by
  rw [weight,two_term v]
  · simp [superpose,v,Ne.symm v]
  intro x t u
  simp [superpose,t,u]

theorem test_action (A : Matrix3 d) (i l j k : ZMod d) (z w : ℂ) :
    applyMap A (superpose i l z w) j k = conj z * A i j k + conj w * A l j k := by
  simp [superpose,applyMap,mul_add,sum_add_distrib,mul_comm]

theorem test_norm (A : Matrix3 d) (i l : ZMod d) (z w : ℂ) :
    normOut A (superpose i l z w) =
      Complex.normSq z * column A i + Complex.normSq w * column A l +
        2 * (conj z * w * innerColumn A i l).re := by
  simp only [normOut,test_action,Complex.normSq_add,map_mul,
    starRingEnd_apply,star_star,column,innerColumn,mul_sum,Complex.re_sum,← sum_add_distrib]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring_nf; simp [mul_comm,mul_left_comm]

def c (F : Unit → Matrix3 d) (a : ℝ) (b : Bool) :=
  (packet (F ()) (shiftAt d b)).drift a

variable {F : Unit → Matrix3 d}

theorem inner (h : 0 ≤ a) (e : Line F a) (v : center d ≠ upper d) :
    innerColumn (F ()) (upper d) (center d) =
      c F a false * conj (c F a true) * (shared d a:ℂ) := by
  have t := trace_out (F:=F) (upper d) (center d)
  simp only [Fintype.sum_unique,cross h e v,← mul_sum,← Complex.ofReal_sum,
    coefficients] at t
  exact t

theorem phase_cancel (z w : ℂ) (u : ℝ) :
    (conj z * w * (z * conj w * ↑u)).re = Complex.normSq z * Complex.normSq w * u := by
  rw [show conj z * w * (z * conj w * ↑u) = (z * conj z)*(w * conj w)*↑u from by ring,
    Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]

end Single

end ClockNetwork.Cloning
