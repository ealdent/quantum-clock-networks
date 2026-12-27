import Formal.ClockEpochSidon
import Formal.ClockBinarySignEquivariance

/-!
Zero all entries connecting different energies of a
diagonal generator. The finite average implements this
projection exactly in every Born functional.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Epoch
open Readout Resonance Register Offset Apparatus Grouped

open BinarySign ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def pinch (F : Z → ℝ) (ρ : Mat Z) : Mat Z :=
  fun i j => if F i = F j then ρ i j else 0

def law (F : Z → ℝ) := Matrix.diagonal fun i => (F i:ℂ)

theorem diagonal_law (h : ExchangeRead.Stationary F ρ) : Commute (law F) ρ := by
  change _ * _ = _ * _
  ext i j
  rw [law,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases g : ρ i j = 0
  · rw [g,mul_zero,zero_mul]
  rw [h _ _ g,mul_comm]

theorem stationary (h : Commute (law F) ρ) : ExchangeRead.Stationary F ρ := by
  intro i j g
  have e := congrArg (fun M : Mat Z => M i j) h.eq
  dsimp only [law] at e
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (ρ i j)] at e
  exact Complex.ofReal_injective (mul_right_cancel₀ g e)

omit [Fintype Z] in
theorem fixed (F : Z → ℝ) (ρ : Mat Z) : ExchangeRead.Stationary F (pinch F ρ) := by
  intro i j p
  by_contra g
  exact p (by simp [pinch,g])

omit [Fintype Z] in
theorem herm (F : Z → ℝ) (a : ρ.IsHermitian) : (pinch F ρ).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases e : F i = F j
  · simp only [pinch,e,if_true]
    exact a.apply i j
  simp [pinch,e,Ne.symm e]

theorem total (T : Operator Z) (ρ : Mat Z) :
    BinaryStates.probability T ρ = ∑ i, ∑ j, (mat T i j * ρ j i).re := by
  simp only [BinaryStates.probability,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Complex.re_sum,mat]

theorem finite_average (F : Z → ℝ) (ρ : Mat Z) (T : Operator Z) :
    ∑ k, BinaryStates.probability T (shifted F ρ (dates F k)) =
      (Fintype.card (Coins (Z × Z)):ℝ) * BinaryStates.probability T (pinch F ρ) := by
  rw [dephase,total]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : F j = F i <;> simp [pinch,h,ExchangeRead.component,mat]

omit [Fintype Z] in
theorem erase (F : Z → ℝ) (ρ : Mat Z) (t : ℝ) :
    pinch F (shifted F ρ t) = pinch F ρ := by
  ext i j
  by_cases e : F i = F j
  · simp [pinch,e,entry,angle,ToneRead.spin,rotation]
  simp [pinch,e]

theorem held {T : Operator Z} (h : Commute (law F) (mat T)) (ρ : Mat Z) (t : ℝ) :
    BinaryStates.probability T (shifted F ρ t) = BinaryStates.probability T (pinch F ρ) := by
  rw [← erase F ρ t,total,total]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : mat T i j = 0
  · simp [e]
  rw [pinch,if_pos (stationary h i j e).symm]

end ClockNetwork.Epoch
