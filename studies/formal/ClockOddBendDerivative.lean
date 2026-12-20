import Formal.ClockOddScoreMidpoint

/-!
Differentiate the finite overlap function twice. Multiplying weights by energy gives the first derivative up to a quarter-turn, and by energy squared gives the negative second derivative.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddBend
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open scoped ComplexConjugate Matrix
open Filter Topology
open UnitaryClock (Model)
open OddLag (First center)
variable {X : Type} [Fintype X] {U : Mat X} {C : Model U} {x : X → ℂ}
variable {p q f g : X → ℝ} {n k j m : ℕ} {s t a b c u v : ℝ}
variable {A B : ℝ × ℝ → ℂ} {R L : ℝ → ℝ} {z : ℂ}

def tilt (p f : X → ℝ) (i : X) := p i * f i
def speed (p f : X → ℝ) (t : ℝ) := Complex.I * OddLag.wave (tilt p f) f t
def accel (p f : X → ℝ) (t : ℝ) := -OddLag.wave (tilt (tilt p f) f) f t

theorem spin (a t : ℝ) :
    HasDerivAt (fun u => ToneRead.spin (a*u)) (Complex.I * a * ToneRead.spin (a*t)) t := by
  have g := ((((hasDerivAt_id' t).const_mul a).ofReal_comp).mul_const Complex.I).cexp
  convert g using 1
  · ext z
    simp only [ToneRead.spin,rotation,Complex.ofReal_mul,mul_one]
  simp only [ToneRead.spin,rotation,Complex.ofReal_mul,mul_one]
  ring_nf

theorem first (p f : X → ℝ) (t : ℝ) :
    HasDerivAt (OddLag.wave p f) (speed p f t) t := by
  have h := HasDerivAt.fun_sum (u:=univ) (fun i _ => (spin (f i) t).const_mul (p i:ℂ))
  convert h using 1
  simp only [speed,OddLag.wave,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [tilt,Complex.ofReal_mul]
  ring

theorem second (p f : X → ℝ) (t : ℝ) : HasDerivAt (speed p f) (accel p f t) t := by
  convert (first (tilt p f) f t).const_mul Complex.I using 1
  rw [accel,speed,← mul_assoc,Complex.I_mul_I,neg_one_mul]

theorem imaginary {D : ℝ → ℂ} (h : HasDerivAt D z t) :
    HasDerivAt (fun x => (D x).im) z.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

end ClockNetwork.OddBend
