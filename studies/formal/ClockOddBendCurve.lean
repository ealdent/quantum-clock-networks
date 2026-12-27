import Formal.ClockOddBendDerivative

/-!
Vary the position of the middle date at a fixed total span. The second derivative includes a cross term and two terms where the derivative lands twice on one factor.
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

def split (p f : X → ℝ) (s u : ℝ) :=
  OddLag.wave p f u * OddLag.wave p f (s-u) * conj (OddLag.wave p f s)

def slope (p f : X → ℝ) (s u : ℝ) :=
  (speed p f u * OddLag.wave p f (s-u) - OddLag.wave p f u * speed p f (s-u)) *
    conj (OddLag.wave p f s)

def curve (p f : X → ℝ) (s u : ℝ) :=
  (accel p f u * OddLag.wave p f (s-u) + OddLag.wave p f u * accel p f (s-u)
    - (speed p f u * speed p f (s-u) + speed p f u * speed p f (s-u))) *
    conj (OddLag.wave p f s)

theorem back {D : ℝ → ℂ} (h : HasDerivAt D z (s-u)) :
    HasDerivAt (fun t => D (s-t)) (-z) u := by
  simpa using h.scomp u ((hasDerivAt_id' u).const_sub s)

theorem start (p f : X → ℝ) (s u : ℝ) :
    HasDerivAt (split p f s) (slope p f s u) u := by
  convert ((first p f u).mul (back (first p f (s-u)))).mul_const
    (conj (OddLag.wave p f s)) using 1
  unfold slope
  ring

theorem bend (p f : X → ℝ) (s u : ℝ) :
    HasDerivAt (slope p f s) (curve p f s u) u := by
  have a := (second p f u).mul (back (first p f (s-u)))
  have b := (first p f u).mul (back (second p f (s-u)))
  convert (a.sub b).mul_const (conj (OddLag.wave p f s)) using 1
  unfold curve
  ring

def graph (p f : X → ℝ) (c s u : ℝ) := c * (split p f s u).im

theorem twice (p f : X → ℝ) (c s u : ℝ) :
    (deriv^[2] (graph p f c s)) u = c * (curve p f s u).im := by
  have a : deriv (graph p f c s) = fun t => c * (slope p f s t).im :=
    funext fun t => ((imaginary (start p f s t)).const_mul c).deriv
  change deriv (deriv (graph p f c s)) u = _
  rw [a]
  exact ((imaginary (bend p f s u)).const_mul c).deriv

end ClockNetwork.OddBend
