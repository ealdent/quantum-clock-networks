import Formal.ClockNearSignPath

/-!
The long arm first contributes at lag d. Every positive overlap through d−1 is real, nonzero and determined by the one-step return.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.NearSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open LateSign (Space head start extra ket gate cycle mode triangle sample)

def echo (n : ℕ) (a b : ℝ) := SignWindow.lag (orbit n a b)

theorem depart (n : ℕ) (a b : ℝ) :
    orbit n a b 1 = (a:ℂ) • extra n + (b:ℂ) • start n := by
  unfold orbit
  rw [SignWindow.next _ _ 0,SignWindow.zero,extra,action,show LateSign.cycle n none = none from rfl]
  rw [LateSign.mode,if_pos rfl]
  rfl

theorem recurrence (n i : ℕ) (a b : ℝ) :
    echo n a b (i+1) = (a:ℂ) * echo n a b i + (b:ℂ) * dot (extra n) (arm n a b i) := by
  have e := congrArg (fun y => LateSign.power (step n a b) i *ᵥ y) (depart n a b)
  simp only [orbit,Matrix.mulVec_add,Matrix.mulVec_smul,LateSign.travel] at e
  unfold echo SignWindow.lag orbit
  rw [SignWindow.zero,e,dot_add_r,dot_scale_r,dot_scale_r]
  rfl

theorem short (a b : ℝ) (p : i ≤ n+1) : echo n a b i = (a:ℂ)^i := by
  induction i with
  | zero =>
    rw [echo,SignWindow.lag,orbit,SignWindow.zero,ready,pow_zero]
  | succ i ih =>
    rw [recurrence,path _ _ (by omega),ih (by omega),pow_succ']
    simp [extra,LateSign.basis]

theorem long (n : ℕ) (a b : ℝ) :
    echo n a b (n+2) = (a:ℂ)^(n+2) + (b:ℂ)^2 * Complex.I := by
  rw [recurrence,short _ _ le_rfl,end_arm,dot_scale_r,dot_sub_r,dot_scale_r,dot_scale_r,
    ready,pow_succ' (a:ℂ) (n+1)]
  simp [extra,LateSign.start,LateSign.basis,head]
  ring

end ClockNetwork.NearSign
