import Formal.ClockCircleStabilitySum

/-!
The excess is exactly the sum of the ordered overlaps between distinct dates in the equally spaced calibrated experiment.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CircleStability
open Readout Resonance Register Offset Apparatus Grouped

open Real PhaseCircle
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {v b : J → ℝ} {m n k : ℕ} {u t x : ℝ}
open ToneRead (spin)
open scoped ComplexConjugate
open EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ExchangeLimit (gap mass)
open ExchangeRead (angle contrast)
open TickLimit (sumState cross)
open scoped ComplexOrder MatrixOrder
variable {Z : Type} [Fintype Z] {ρ : Mat Z} {F : Z → ℝ} {s : ℝ}


omit [Fintype Z] in
theorem entry (m : ℕ) (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (i j : Z) :
    sumState (TickLimit.list m F ρ s) i j =
      ρ i j * ∑ k : Fin m, spin (2*angle F s i j)^k.val := by
  simp only [sumState,TickLimit.list,Matrix.sum_apply,ExchangeLimit.date,
    ExchangeRead.entry,mul_sum,ToneRead.power,ExchangeRead.angle]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_comm (ρ i j)]
  congr 2
  ring

omit [Fintype Z] in
theorem squared (m : ℕ) (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (i j : Z) :
    ‖sumState (TickLimit.list m F ρ s) i j‖^2 =
      ‖ρ i j‖^2 * kernel (cos (2*angle F s i j)) m := by
  rw [entry,norm_mul,mul_pow,CircleStability.sum]

theorem overlaps (h : State ρ) (m : ℕ) (F : Z → ℝ) (s : ℝ) :
    excess m (ExchangeLimit.mass ρ) (ExchangeLimit.gap F s) = TickLimit.cross (TickLimit.list m F ρ s) := by
  have z := TickLimit.schedule h F s m
  have y := TickLimit.inner z
  rw [TickLimit.split (TickLimit.sum_hermitian z),Fintype.card_fin] at y
  simp only [ExchangeLimit.mass,squared] at y
  rw [excess,ExchangeLimit.total h]
  exact sub_eq_iff_eq_add.mpr (y.trans (add_comm _ _))

def loss (m : ℕ) (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) :=
  purity ρ * PhaseCircle.constant m - contrast F ρ s

theorem calendar (h : State ρ) (p : 0 < m) (u : purity ρ ≤ (m:ℝ)*diagonalMass ρ)
    (F : Z → ℝ) (s : ℝ) :
    TickLimit.cross (TickLimit.list m F ρ s) ≤ 30*π*(m:ℝ)^5*loss m F ρ s := by
  have z := stability p (ExchangeLimit.admissible h F s u)
  rwa [overlaps h,ExchangeLimit.score,ExchangeLimit.total h] at z

end ClockNetwork.CircleStability
