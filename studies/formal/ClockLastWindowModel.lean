import Formal.ClockLastWindowRecurrence

/-!
Every orbit with the forced zeros has exactly the return amplitudes of the explicit splitter, up to one phase per step. This is an identity of all lags, independent of support dimension.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

structure Coordinates (f : ℕ → X → ℂ) (n : ℕ) (w : ℂ) (a b : ℝ) (z : ℂ) : Prop where
  source : Orbit f
  phase : Complex.normSq w = 1
  first : a = ‖lag f (n+1)‖
  law : Split (adjust w f) (n+1) a b z

theorem model (u : Orbit f) (h : Fintype.card X ≤ n+2) (q : Gap f (n+1)) :
    ∃ w a b z, Coordinates f n w a b z := by
  obtain ⟨w,p,g,e,i⟩ := choose_phase q (by omega)
  obtain ⟨b,z,r⟩ := parameters (adjusted u p) g e (by omega) h i
  exact ⟨w,_,b,z,u,p,rfl,r⟩

theorem Coordinates.nonneg (c : Coordinates f n w a b z) : 0 ≤ a :=
  c.first.symm ▸ norm_nonneg _

theorem Coordinates.lags (c : Coordinates f n w a b z) (i : ℕ) :
    w^i * lag f i = echo n a b z i :=
  (shifted ..).symm.trans (c.law.all_lags (adjusted c.source c.phase) i)

theorem Coordinates.triangles (c : Coordinates f n w a b z) (i j : ℕ) :
    triangle f i j = triangle (LateSign.orbit n a b z) i j := by
  rw [← unchanged c.phase,triangle,triangle,shifted,shifted,shifted,c.lags,c.lags,c.lags]
  rfl

theorem Coordinates.signal (c : Coordinates f n w a b z) :
    |(triangle f (n+1) (n+1)).im| = b^2 * a^(n+2) * |(z^(n+1)).im| := by
  rw [c.triangles,LateSign.signal n c.law.norm z,abs_of_nonneg c.nonneg]

theorem Coordinates.real_phase (c : Coordinates f n w a b z)
    (h : (triangle f (n+1) (n+1)).im = 0) : conj (z^(n+1)) = z^(n+1) := by
  by_cases r : a = 0 ∨ b = 0
  · rw [map_pow,c.law.endpoint r]
  push Not at r
  have v := c.signal
  rw [h,abs_zero,eq_comm] at v
  have y := (mul_eq_zero.mp v).resolve_left
    (mul_ne_zero (pow_ne_zero _ r.2) (pow_ne_zero _ r.1))
  have l := abs_eq_zero.mp y
  exact Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im,l,neg_zero])

end ClockNetwork.LastWindow
