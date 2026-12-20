import Formal.ClockHorizonWindow

/-!
The detuning size is attained at a central label, including for even ladder lengths.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Horizon
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}

open Real
open GridRadius (code)
open FiniteLadder (OnGrid)
variable {τ ε : ℝ}

open QuadraticLadder (radius bow Freq H size bound flag)
open PhaseAccuracy (Safe budget)
variable {θ : ℝ}


theorem middle (p : 0 < d) : ∃ i : Fin d, bow i = radius d := by
  let i : Fin d := ⟨(d-1)/2,by omega⟩
  have s : d = 2*i.val + 1 ∨ d = 2*i.val + 2 := by dsimp [i]; omega
  have z : radius d = i.val*(d-1-i.val) := by
    rw [QuadraticLadder.radius]
    have b : (d-1)^2 = 4*(i.val*(d-1-i.val)) ∨
        (d-1)^2 = 4*(i.val*(d-1-i.val))+1 := by
      rcases s with e|e
      · left
        rw [show d-1 = 2*i.val by omega,show 2*i.val-i.val = i.val by omega]
        ring
      right
      rw [show d-1 = 2*i.val+1 by omega,show 2*i.val+1-i.val = i.val+1 by omega]
      ring
    omega
  refine ⟨i,?_⟩
  rw [z,bow,Nat.cast_mul,Nat.cast_sub (by omega : i.val ≤ d-1),Nat.cast_sub p,Nat.cast_one]

theorem peak (p : 0 < d) (D : ℕ) :
    ∃ i : Fin d, QuadraticLadder.left d D i - i.val = size d D := by
  obtain ⟨i,u⟩ := middle p
  refine ⟨i,?_⟩
  rw [QuadraticLadder.left,code,u,add_sub_cancel_left,Int.cast_natCast]
  rfl

end ClockNetwork.Horizon
