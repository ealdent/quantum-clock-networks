import Formal.ClockLateSignReturn

/-!
The return amplitudes on the first two traversals. At the last date two contributions meet. The second one carries the phase accumulated in the extra mode.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)

def power (U : Mat X) (i : ℕ) := U^i

theorem travel (U : Mat X) (x : X → ℂ) (i j : ℕ) :
    power U i *ᵥ SignWindow.run U x j = SignWindow.run U x (i+j) := by
  rw [power,SignWindow.run,SignWindow.run,Matrix.mulVec_mulVec,pow_add]

def echo (n : ℕ) (a b : ℝ) (z : ℂ) := SignWindow.lag (orbit n a b z)

theorem recurrence (n i : ℕ) (h : a^2+b^2=1) (z : ℂ) :
    let f := echo n a b z
    f (n+1+(i+1)) = (a:ℂ)*f (i+1) + z*(f i - (a:ℂ)*f (n+1+i)) := by
  have q := congrArg (fun y => power (step n a b z) i *ᵥ y) (relation n h z)
  simp only [orbit,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_sub] at q
  simp only [travel,add_zero] at q
  rw [show i+(n+1+1)=n+1+(i+1) by omega,show i+(n+1)=n+1+i by omega] at q
  dsimp only [echo,SignWindow.lag,orbit]
  rw [q,dot_add_r,dot_scale_r,dot_scale_r,dot_sub_r,dot_scale_r]

theorem empty (p : 0 < i) (e : i ≤ n) : echo n a b z i = 0 :=
  quiet _ _ _ p e

theorem initial (n : ℕ) (a b : ℝ) (z : ℂ) : echo n a b z 0 = 1 := by
  rw [echo,SignWindow.lag,orbit,SignWindow.zero,ready]

theorem return_value (n : ℕ) (a b : ℝ) (z : ℂ) : echo n a b z (n+1) = (a:ℂ) :=
  returns ..

theorem second (h : a^2+b^2=1) (z : ℂ) (p : i ≤ n) :
    echo n a b z (n+1+(i+1)) = (a:ℂ)*echo n a b z (i+1) +
      (b:ℂ)^2 * (-(a:ℂ))^i * z^(i+1) := by
  induction i with
  | zero =>
    have k : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast h
    have e := recurrence n 0 h z
    dsimp only at e
    rw [e,initial,add_zero,return_value]
    linear_combination -z*k
  | succ i ih =>
    have e := recurrence n (i+1) h z
    dsimp only at e
    rw [e,ih (by omega),empty (by omega : 0 < i+1) (by omega),
      pow_succ (-(a:ℂ)),pow_succ z (i+1)]
    ring

theorem final_echo (n : ℕ) (h : a^2+b^2=1) (z : ℂ) :
    echo n a b z (2*(n+1)) = (a:ℂ)^2 + (b:ℂ)^2 * (-(a:ℂ))^n * z^(n+1) := by
  rw [two_mul,second h z le_rfl,return_value,pow_two (a:ℂ)]

end ClockNetwork.LateSign
