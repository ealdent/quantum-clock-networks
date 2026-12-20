import Formal.ClockFullPeriodHarmonic

/-!
A diagonal d-level step with period d+1. The deleted mode has zero weight. Real nonnegative source amplitudes realize the specified moments.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FullPeriod
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {f g : ℕ → X → ℂ} {U : Mat X} {v : X → ℂ}
variable {d n i j l m : ℕ} {z : ℂ}
variable {k : Fin (d+1)}

local instance (priority := 2000) : DecidableEq (Fin d) := fun a b => Classical.propDecidable (a=b)

def step (k : Fin (d+1)) : Mat (Fin d) :=
  Matrix.diagonal fun i => BandClock.node (k.succAbove i)

def start (k : Fin (d+1)) (z : ℂ) (i : Fin d) : ℂ :=
  Real.sqrt (raw k z (k.succAbove i) / mass k z)

def orbit (k : Fin (d+1)) (z : ℂ) := SignWindow.run (step k) (start k z)

theorem valid (k : Fin (d+1)) : BasisChange (step k) := by
  rw [step,BasisChange,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext j
  simpa only [Pi.star_apply,Complex.star_def,mul_comm,pow_one] using
    (BandClock.cancel (k.succAbove j) 1)

theorem output (k : Fin (d+1)) (z : ℂ) (j : ℕ) (i : Fin d) :
    orbit k z j i = BandClock.node (k.succAbove i) ^ j * start k z i := by
  rw [orbit,SignWindow.run,step,Matrix.diagonal_pow,Matrix.mulVec_diagonal,Pi.pow_apply]

theorem cycle (k : Fin (d+1)) (j : ℕ) :
    step k ^ j = step k ^ (j % (d+1)) := by
  have e : step k ^ (d+1) = 1 := by
    rw [step,Matrix.diagonal_pow,← Matrix.diagonal_one]
    congr 1
    funext i
    rw [Pi.pow_apply,period]
  conv_lhs => rw [← Nat.mod_add_div j (d+1),pow_add,pow_mul,e,one_pow,mul_one]

theorem squared (h : Minimum k z) (w : 0 < mass k z) (i : Fin d) :
    conj (start k z i) * start k z i =
      (raw k z (k.succAbove i) : ℂ) / (mass k z : ℂ) := by
  rw [start,Complex.conj_ofReal,← Complex.ofReal_mul,← pow_two,
    Real.sq_sqrt (div_nonneg (h _) w.le),Complex.ofReal_div]

end ClockNetwork.FullPeriod
