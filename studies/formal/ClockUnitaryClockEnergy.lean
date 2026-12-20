import Formal.ClockUnitaryClockNormal
import Formal.ClockToneReadDisk

/-!
Every finite unitary is a one-step phase evolution in some basis, with energies in [0,2π). The energy scale fixes the sampling interval at one.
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

def level (z : ℂ) := if z.arg < 0 then 2 * Real.pi + z.arg else z.arg

theorem range (z : ℂ) : 0 ≤ level z ∧ level z < 2 * Real.pi := by
  unfold level
  split <;> constructor <;> linarith [Complex.neg_pi_lt_arg z,Complex.arg_le_pi z,Real.pi_pos]

theorem spin_level (w : Complex.normSq z = 1) : spin (level z) = z := by
  rw [Complex.normSq_eq_norm_sq] at w
  have r : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have p := ToneRead.polar z
  rw [r,Complex.ofReal_one,one_mul] at p
  have t : spin (2 * Real.pi) = 1 := by
    simp only [spin,rotation,mul_one,Complex.ofReal_mul,Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I]
  unfold level
  split
  · rw [ToneRead.add,t,one_mul,p]
  exact p

def Levels (F : X → ℝ) := ∀ i, 0 ≤ F i ∧ F i < 2 * Real.pi

def phases (F : X → ℝ) (t : ℝ) := Matrix.diagonal fun i => spin (F i * t)

theorem energy (h : BasisChange U) : ∃ (V : Mat X) (F : X → ℝ),
    BasisChange V ∧ Levels F ∧ basis V U = phases F 1 := by
  obtain ⟨V,r,v,n,e⟩ := diagonal h
  refine ⟨V,fun i => level (r i),v,fun i => range _,?_⟩
  simp only [phases,mul_one,spin_level (n _),e]

theorem shift (F : X → ℝ) (t : ℝ) : BasisChange (phases F t) := by
  rw [phases,BasisChange,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext i
  simp only [Pi.star_apply,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,ToneRead.unit,one_pow,Complex.ofReal_one]

end ClockNetwork.UnitaryClock
