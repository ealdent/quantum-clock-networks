import Formal.ClockUnitaryClockEvolution

/-!
A continuous model of a prescribed unitary step, including the adjoint for negative time and arbitrary real starting origins.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}
open ToneRead (spin)
variable {F : X → ℝ} {t s : ℝ}

structure Model (U : Mat X) where
  V : Mat X
  F : X → ℝ
  valid : BasisChange V
  bounded : Levels F
  match_step : basis V U = phases F 1

theorem realize (h : BasisChange U) : Nonempty (Model U) := by
  obtain ⟨W,G,v,b,e⟩ := energy h
  exact ⟨W,G,v,b,e⟩

def drive (C : Model U) := evolution C.V C.F

theorem origin (C : Model U) : drive C 0 = 1 := by
  rw [drive,evolution,zero,mul_one,Matrix.mul_eq_one_comm.mp C.valid]

theorem one (C : Model U) : drive C 1 = U := by
  have e := Matrix.mul_eq_one_comm.mp C.valid
  rw [drive,evolution,← C.match_step,basis,← mul_assoc,← mul_assoc,e,one_mul,
    mul_assoc,e,mul_one]

theorem adjoint (C : Model U) (s : ℝ) : drive C (-s) = (drive C s)ᴴ := by
  simp only [drive,evolution,negative,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem samples (C : Model U) (n : ℕ) :
    drive C n = U^n ∧ drive C (-(n:ℝ)) = Uᴴ^n := by
  have e : drive C n = U^n := by
    induction n with
    | zero => rw [Nat.cast_zero,origin,pow_zero]
    | succ n ih =>
      have k : drive C ((n:ℝ)+1) = drive C n * drive C 1 := group C.valid _ _ _
      rw [Nat.cast_succ,k,ih,one,pow_succ]
  exact ⟨e,by rw [adjoint,e,Matrix.conjTranspose_pow]⟩

theorem transport (C : Model U) (s : ℝ) :
    C.Vᴴ * drive C s = phases C.F s * C.Vᴴ := by
  rw [drive,evolution,← mul_assoc,← mul_assoc,show C.Vᴴ*C.V=1 from C.valid,one_mul]

theorem commutes (C : Model U) (s : ℝ) : Commute (drive C s) U := by
  have h : drive C s * drive C 1 = drive C 1 * drive C s := by
    rw [drive,← group C.valid,← group C.valid,add_comm]
  rwa [one] at h

end ClockNetwork.UnitaryClock
