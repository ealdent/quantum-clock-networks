import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
Stationarity alone always admits a neutral alternative to a selected
ground state. Read the command and all other outcomes in one complete
orthonormal basis, retaining every command value in each remote slice.
-/
noncomputable section
namespace ClockNetwork.StillNeutral
open Matrix Finset
open scoped ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

def neutral (I : Type*) [Fintype I] [DecidableEq I] : Matrix I I ℂ :=
  (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix I I ℂ)

theorem density [Nonempty I] : (neutral I).PosSemidef ∧ (neutral I).trace = 1 := by
  constructor
  · apply PosSemidef.one.smul
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  · have h : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [neutral, trace_smul, trace_one, h]

/-- This includes every Hermitian Hamiltonian. -/
theorem stationary (H : Matrix I I ℂ) : H * neutral I = neutral I * H := by
  simp [neutral]

theorem basis {U : Matrix I I ℂ} (h : Uᴴ * U = 1) :
    Uᴴ * neutral I * U = neutral I := by
  rw [stationary, Matrix.mul_assoc, h, Matrix.mul_one]

def weight (U : Matrix I I ℂ) (i : I) := (Uᴴ * neutral I * U) i i |>.re

theorem uniform {U : Matrix I I ℂ} (h : Uᴴ * U = 1) (i : I) :
    weight U i = (Fintype.card I : ℝ)⁻¹ := by
  rw [weight, basis h]
  simp [neutral]

variable {E : Type*} [Fintype E] [DecidableEq E] {U : Matrix (Bool × E) (Bool × E) ℂ}

/-- For any predicate on all remaining outcomes, the numerator counts
the one successful command at each e. The denominator counts both. -/
theorem chance (h : Uᴴ * U = 1) (F : E → Bool) (s : Finset E) (hs : s.Nonempty) :
    (∑ e ∈ s, weight U (F e,e)) /
    (∑ e ∈ s, (weight U (false,e) + weight U (true,e))) = 1/2 := by
  letI : Nonempty E := ⟨hs.choose⟩
  have hp : (0:ℝ) < Fintype.card (Bool × E) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  simp only [uniform h, sum_const, nsmul_eq_mul]
  apply (div_eq_iff (mul_pos hc (add_pos (inv_pos.mpr hp) (inv_pos.mpr hp))).ne').mpr
  ring

end ClockNetwork.StillNeutral
