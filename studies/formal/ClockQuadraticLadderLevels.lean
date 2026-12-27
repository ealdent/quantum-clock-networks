import Formal.ClockTwoReadWeak
import Formal.ClockEpochPeriodLottery

/-!
A fixed-endpoint quadratic perturbation on an explicit rational grid. R is the maximum integer displacement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.QuadraticLadder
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


def radius (d : ℕ) := (d-1)^2 / 4
def bow (i : Fin d) : ℤ := (i.val:ℤ)*((d:ℤ)-1-i.val)
def left (d D : ℕ) := code D (bow (d:=d))
def right (d D : ℕ) (i : Fin d) := (d:ℝ)-1-left d D i
def size (d D : ℕ) := (radius d:ℝ)/D

theorem ends (d : ℕ) : Ends (bow (d:=d)) := by
  intro i p
  unfold bow
  rcases p with e|e
  · simp [e]
  rw [show (d:ℤ)-1-i.val = 0 by omega,mul_zero]

theorem between (i : Fin d) : 0 ≤ bow i ∧ bow i ≤ radius d := by
  have k : (d:ℤ)-1-i.val ≥ 0 := by omega
  refine ⟨mul_nonneg (by positivity) k,?_⟩
  have z : 4*bow i ≤ ((d-1 : ℕ):ℤ)^2 := by
    rw [bow,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    linarith only [sq_nonneg ((d:ℤ)-1-2*i.val)]
  unfold radius
  rw [← Nat.cast_pow] at z
  omega

theorem fits (d : ℕ) : Fits (bow (d:=d)) (radius d) :=
  fun i => (abs_of_nonneg (between i).1).le.trans (between i).2

theorem package (p : 0 < d) (u : 2*radius d < D) (t : size d D < η) :
    Ladder (left d D) (right d D) η ∧ OnGrid (left d D) D ∧ OnGrid (right d D) D := by
  have q : 0 < D := by omega
  have a := GridRadius.ladder p (ends d) (fits d) u ((div_lt_iff₀ (by positivity : (0:ℝ)<D)).mp t
    |>.trans_eq (mul_comm _ _))
  have b := GridRadius.mesh q a
  exact ⟨a,b,CompactGrid.partner a b⟩

end ClockNetwork.QuadraticLadder
