import Formal.ClockCircleStabilityForcing

/-!
The recurrence at order m starts with two zero differences. A Fejér polynomial two orders shorter gives a uniform upper envelope.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CircleStability
open Readout Resonance Register Offset Apparatus Grouped

open Real PhaseCircle
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {v b : J → ℝ} {m n k : ℕ} {u t x : ℝ}
open ToneRead (spin)
open scoped ComplexConjugate


def slack (w a : I → ℝ) (v b : J → ℝ) (u : ℝ) (m n : ℕ) :=
  kernel u n * excess m w a - difference w a v b u (n+2)

theorem climb (h : 1 < u) (g : Positive m w a) (e : Rule m v b)
    (c : ∑ i, w i = ∑ j, v j) (p : n+3 ≤ m) :
    0 ≤ slack w a v b u m n ∧ slack w a v b u m n ≤ slack w a v b u m (n+1) := by
  induction n with
  | zero =>
    obtain ⟨x,y⟩ := begins (a:=a) h (by omega) e c
    simp only [slack,Nat.reduceAdd,kernel,x,y,zero_mul,sub_self,one_mul,le_refl,true_and]
    exact sub_nonneg.mpr (twice p g)
  | succ n ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    have z := x.trans y
    refine ⟨z,?_⟩
    have r := mul_nonneg (sub_nonneg.mpr h.le) z
    unfold slack at r y ⊢
    rw [kernel,forcing h e c (show n+2 < m by omega)]
    linarith only [r,y,partial_le g (show n+3 ≤ m by omega)]

theorem shorter (h : 1 < u) (g : Positive (n+2) w a) (e : Rule (n+2) v b)
    (c : ∑ i, w i = ∑ j, v j) :
    difference w a v b u (n+2) ≤ kernel u n * excess (n+2) w a := by
  cases n with
  | zero => rw [(begins h le_rfl e c).1,kernel,zero_mul]
  | succ n =>
    obtain ⟨x,y⟩ := climb h g e c (n:=n) le_rfl
    exact sub_nonneg.mp (x.trans y)

theorem ratio (h : 1 < u) (n : ℕ) :
    2*(u+1)*(1+(u-1)*kernel u n) ≤ kernel u (n+2) := by
  cases n with
  | zero => simp [kernel];linarith
  | succ n =>
    have y : 1 ≤ 2*u^2-2*u+1 := by nlinarith only [h]
    have t := mul_le_mul_of_nonneg_right y (up h.le (n+1)).1
    have w := mul_le_mul_of_nonneg_left (up h.le n).2.le (by linarith only [h] : 0 ≤ 2*u)
    rw [kernel,kernel]
    linarith only [h,t,w,(up h.le (n+1)).1]

end ClockNetwork.CircleStability
