import Formal.ClockCycleProbeChance

/-!
Three exact real probabilities from the cycle projectors, with signs fixed by the direction of permutation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleProbe
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}

def omega : ℂ := ⟨-1/2, Real.sqrt 3/2⟩

theorem plain : Root 1 := by simp [Root]

theorem primitive : Root omega := by
  have p := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor <;> apply Complex.ext <;>
    simp only [omega,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.one_re,Complex.one_im] <;> nlinarith

theorem other : Root (conj omega) := by
  refine ⟨by rw [starRingEnd_self_apply,mul_comm,primitive.1],?_⟩
  simpa only [map_mul,starRingEnd_self_apply] using congrArg (conj : ℂ → ℂ) primitive.2

theorem real_part (h : State A) (g : State B) (k : State C) :
    read 1 A B C = (1 + 2*(phase A B C).re)/3 := by
  rw [chance h g k,one_mul]

theorem minus (h : State A) (g : State B) (k : State C) :
    read omega A B C = (1 - (phase A B C).re - Real.sqrt 3 * (phase A B C).im)/3 := by
  rw [chance h g k,Complex.mul_re,omega]
  dsimp;ring

theorem plus (h : State A) (g : State B) (k : State C) :
    read (conj omega) A B C = (1 - (phase A B C).re + Real.sqrt 3 * (phase A B C).im)/3 := by
  rw [chance h g k,Complex.mul_re,Complex.conj_re,Complex.conj_im,omega]
  dsimp;ring

theorem imaginary (h : State A) (g : State B) (k : State C) :
    (read (conj omega) A B C - read omega A B C) * (Real.sqrt 3 / 2) =
      (phase A B C).im := by
  rw [minus h g k,plus h g k]
  linear_combination (phase A B C).im/3 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

end ClockNetwork.CycleProbe
