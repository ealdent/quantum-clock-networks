import Formal.ClockLastWindowGauge

/-!
With all earlier lags zero, f₁ through fₜ are orthonormal. Subtract their projections from the two outer vectors. The residuals have equal squared norm, including the limits zero and one.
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

def left (f : ℕ → X → ℂ) (t : ℕ) (a : ℝ) := f 0 - (a:ℂ) • f t
def right (f : ℕ → X → ℂ) (t : ℕ) (a : ℝ) := f (t+1) - (a:ℂ) • f 1

theorem quiet (u : Orbit f) (g : Gap f t) (p : i < j) (q : j < i+t) :
    dot (f i) (f j) = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p.le
  rw [stationary u]
  exact g _ (by omega) (by omega)

theorem left_zero (u : Orbit f) (g : Gap f t) (e : lag f t = (a:ℂ)) (p : 0 < i) (q : i ≤ t) :
    dot (f i) (left f t a) = 0 := by
  rw [left,dot_sub_r,dot_scale_r]
  rcases q.eq_or_lt with rfl|l
  · rw [u.normal,← dual,show dot (f 0) (f i) = _ from e,Complex.conj_ofReal,mul_one,sub_self]
  rw [← dual,quiet u g p (by omega),map_zero,quiet u g l (by omega),mul_zero,sub_zero]

theorem right_zero (u : Orbit f) (g : Gap f t) (e : lag f t = (a:ℂ)) (p : 0 < i) (q : i ≤ t) :
    dot (f i) (right f t a) = 0 := by
  rw [right,dot_sub_r,dot_scale_r]
  rcases eq_or_lt_of_le (show 1 ≤ i from p) with rfl|l
  · rw [show t+1 = 1+t by omega,stationary u,e,u.normal,mul_one,sub_self]
  rw [quiet u g (by omega) (by omega),← dual,quiet u g l (by omega),map_zero,mul_zero,sub_zero]

theorem left_size (u : Orbit f) (g : Gap f t) (e : lag f t = (a:ℂ)) (p : 0 < t) :
    dot (left f t a) (left f t a) = 1 - (a:ℂ)^2 ∧
    dot (f 0) (left f t a) = 1 - (a:ℂ)^2 := by
  have h : dot (f 0) (left f t a) = 1 - (a:ℂ)^2 := by
    rw [left,dot_sub_r,dot_scale_r,u.normal,show dot (f 0) (f t) = _ from e,pow_two]
  refine ⟨?_,h⟩
  change dot (f 0 - (a:ℂ) • f t) _ = _
  rw [dot_sub_l,dot_scale_l,left_zero u g e p le_rfl,mul_zero,sub_zero,h]

theorem right_size (u : Orbit f) (g : Gap f t) (e : lag f t = (a:ℂ)) (p : 0 < t) :
    dot (right f t a) (right f t a) = 1 - (a:ℂ)^2 := by
  change dot (f (t+1) - (a:ℂ) • f 1) _ = _
  rw [dot_sub_l,dot_scale_l,right_zero u g e one_pos p,mul_zero,sub_zero,right,
    dot_sub_r,dot_scale_r,u.normal,← dual,show t+1 = 1+t by omega,stationary u,e,
    Complex.conj_ofReal,pow_two]

end ClockNetwork.LastWindow
