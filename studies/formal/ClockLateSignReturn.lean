import Formal.ClockLateSignClock

/-!
Calculate the first nonzero overlap and a vector recurrence for every subsequent return to the source.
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

theorem early (a b : ℝ) (z : ℂ) (h : i ≤ n) :
    orbit n a b z i = ket (some ⟨i,by omega⟩) := by
  induction i with
  | zero => exact SignWindow.zero _ _
  | succ i ih =>
    unfold orbit
    rw [SignWindow.next,← orbit,ih (by omega),shift _ _ _ (by omega)]

theorem wrap (n : ℕ) (a b : ℝ) (z : ℂ) :
    orbit n a b z (n+1) = (a:ℂ) • start n + (b:ℂ) • extra n := by
  unfold orbit
  rw [SignWindow.next,← orbit,early _ _ _ le_rfl,action]
  have q : cycle n (some ⟨n,by omega⟩) = head n := congrArg some finRotate_last
  rw [q,mode,if_pos rfl]
  rfl

theorem returns (n : ℕ) (a b : ℝ) (z : ℂ) :
    lag (orbit n a b z) (n+1) = (a:ℂ) := by
  rw [SignWindow.lag,wrap,orbit,SignWindow.zero,dot_add_r,dot_scale_r,dot_scale_r,ready]
  simp [start,extra,basis,head]

theorem quiet (a b : ℝ) (z : ℂ) (p : 0 < i) (h : i ≤ n) :
    lag (orbit n a b z) i = 0 := by
  rw [SignWindow.lag,early _ _ _ h,orbit,SignWindow.zero,start,basis]
  simp [head,Fin.ext_iff,p.ne]

omit [Fintype X] in
theorem combine (h : a^2+b^2=1) (u v : X → ℂ) (z : ℂ) :
    (b:ℂ) • z • ((b:ℂ) • u - (a:ℂ) • v) =
      z • (u - (a:ℂ) • ((a:ℂ) • u + (b:ℂ) • v)) := by
  have e : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast h
  calc
    _ = z • ((((a:ℂ)^2+(b:ℂ)^2) • u) -
        (a:ℂ) • ((a:ℂ) • u + (b:ℂ) • v)) := by module
    _ = _ := by rw [e,one_smul]

theorem relation (n : ℕ) (h : a^2+b^2=1) (z : ℂ) :
    orbit n a b z (n+1+1) = (a:ℂ) • orbit n a b z 1 +
      z • (orbit n a b z 0 - (a:ℂ) • orbit n a b z (n+1)) := by
  unfold orbit
  rw [SignWindow.next _ _ (n+1),SignWindow.next _ _ 0,SignWindow.zero,← orbit,wrap,
    Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,exit_step,combine h]

end ClockNetwork.LateSign
