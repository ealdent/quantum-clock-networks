import Formal.ClockBlindCostForm

/-!
Squares of the two odd coordinates are unsigned polynomials with the appropriate port costs. Their product gives the signed cubic multiplied by the sine and cosine factors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindCost
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BlindFrame (oddPart plane localEntry rotated charge mid antisym)
open PortPoly (Lab Wins amplitude)
open LagMoment (Terms)
open PortRead (gain)
open scoped Matrix ComplexConjugate Real
variable {I : Type} [Fintype I] {i j k l n m a b : ℕ} {p q t u : ℝ}
variable {f g : ℝ → ℝ → ℝ} {F G : ℝ → ℝ → ℂ} {c z : ℂ} {x y : Lab}
variable {s w : Fin 3}

def first (p u : ℝ) := PortPoly.overlap p * u
def second (p u : ℝ) := PortPoly.overlap p * u^2

theorem low : Terms 2 first := by
  have w : LagMoment.term 1 1 1 = first := by funext;simp [LagMoment.term,first]
  exact w ▸ (Terms.one 1 (a:=1) (e:=1) le_rfl (by omega) le_rfl)

theorem high : Terms 2 second := by
  have w : LagMoment.term 1 1 2 = second := by funext;simp [LagMoment.term,second]
  exact w ▸ (Terms.one 1 (a:=1) (e:=2) (by omega) le_rfl le_rfl)

def timeSquare (p u : ℝ) := 8*first p u - 4*second p u
def sideSquare (p u : ℝ) := 4*second p u - 16*(first p u * first p u)

theorem time_cost : Terms 2 timeSquare := (low.smul 8).sub (high.smul 4)
theorem side_cost : Terms 4 sideSquare :=
  ((high.smul 4).raise (by omega)).sub ((low.mul low).smul 16)

theorem square_time (h : p ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    oddPart p t ^ 2 = timeSquare p (PortRead.gain t) := by
  rw [oddPart,mul_pow,mul_pow,PortPoly.square _ h,timeSquare,first,second,
    PortPoly.overlap,PortRead.gain]
  linear_combination 4*p*(1-p) * Real.sin_sq_add_cos_sq t

theorem square_side (h : p ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    cross p t ^ 2 = sideSquare p (PortRead.gain t) := by
  rw [cross,mul_pow,mul_pow,PortPoly.square _ h,sideSquare,first,second,PortPoly.overlap]
  ring

def scale (t : ℝ) := Real.sin t * PortRead.gain t

theorem signed (h : p ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    oddPart p t * cross p t = 4 * scale t * PortPoly.skew p := by
  rw [oddPart,cross,scale,PortPoly.skew,PortPoly.overlap]
  linear_combination (4 * Real.sin t * (1-2*p) * PortRead.gain t) * PortPoly.square p h

theorem scale_pos (h : t ∈ Set.Ioo (0:ℝ) π) : 0 < scale t :=
  mul_pos (Real.sin_pos_of_pos_of_lt_pi h.1 h.2) (PortRead.gains h).1

end ClockNetwork.BlindCost
