import Formal.ClockQuadratureSignal

/-!
Two numbered probes track perpendicular components.
A quarter turn rotates the observed pair by plus or
minus ninety degrees, independently of the origin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Quadrature
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness ClockTrials
open scoped ComplexConjugate
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {A : X → ℝ} {B : Y → ℝ} {ρ : Mat (X × Y)}
variable {i j : X × Y} {s t g a b ε : ℝ} {z : ℂ} {f : Bool}

open Real

def circle (g b : ℝ) (z : ℂ) : Table Bool := fun d t =>
  b + (reference d * rotating g z t).re

theorem exact_curve (A : X → ℝ) (h : State ρ) (i j : X × Y) :
    readings A ρ i j = circle (gap A i j) (baseline ρ i j) (ρ i j) :=
  funext fun d => funext fun t => harmonic A h i j d t

theorem axes (g b t : ℝ) (z : ℂ) :
    circle g b z false t = b + (rotating g z t).re ∧
    circle g b z true t = b + (rotating g z t).im := by
  simp [circle,reference]

theorem delta (d : g ≠ 0) (z : ℂ) (x t : ℝ) (f : Bool) :
    rotating g z (t + ToneRead.signed f (x/g)) =
      ToneRead.spin (ToneRead.signed f x) * rotating g z t := by
  have e : g * ToneRead.signed f (x/g) = ToneRead.signed f x := by
    cases f <;> simp [ToneRead.signed,mul_div_cancel₀ _ d]
  rw [rotating,rotating,mul_add,e,add_comm,ToneRead.add,mul_assoc]

theorem half (d : g ≠ 0) (z : ℂ) (t : ℝ) (f : Bool) :
    rotating g z (t + ToneRead.signed f (π/g)) = -rotating g z t := by
  have a : ToneRead.spin (ToneRead.signed f π) = -1 := by
    apply Complex.ext <;> cases f <;> simp [ToneRead.signed,(ToneRead.components _).1,
      (ToneRead.components _).2]
  rw [delta d,a,neg_one_mul]

theorem quarter (d : g ≠ 0) (z : ℂ) (t : ℝ) (f : Bool) :
    rotating g z (t + ToneRead.signed f ((π/2)/g)) =
      (if f then Complex.I else -Complex.I) * rotating g z t := by
  have a : ToneRead.spin (ToneRead.signed f (π/2)) = if f then Complex.I else -Complex.I := by
    apply Complex.ext <;> cases f <;> simp [ToneRead.signed,(ToneRead.components _).1,
      (ToneRead.components _).2]
  rw [delta d,a]

theorem radius (g t : ℝ) (z : ℂ) :
    (rotating g z t).re^2 + (rotating g z t).im^2 = ‖z‖^2 := by
  rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,rotating,norm_mul,
    ToneRead.unit,one_mul]

end ClockNetwork.Quadrature
