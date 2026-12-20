import Formal.ClockPhaseCircleLimit
import Formal.ClockQuadraticLadderLottery

/-!
The exchange weights are the squared moduli of matrix entries. Their harmonics are overlaps of two positive density matrices.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeLimit
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}


def mass (ρ : Mat Z) (p : Z × Z) := ‖ρ p.1 p.2‖^2
def gap (F : Z → ℝ) (s : ℝ) (p : Z × Z) := ExchangeRead.angle F s p.1 p.2

theorem total (h : State ρ) : ∑ p, mass ρ p = purity ρ := by
  rw [Fintype.sum_prod_type,QuadraticLadder.mass h]
  rfl

theorem score (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) :
    PhaseCircle.score (mass ρ) (gap F s) = ExchangeRead.contrast F ρ s := by
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem term (h : State ρ) (F : Z → ℝ) (t : ℝ) (i j : Z) :
    (ExchangeRead.shifted F ρ t i j * ρ j i).re =
      ‖ρ i j‖^2 * cos ((F i-F j)*t) := by
  have u : ρ j i = conj (ρ i j) := (h.positive.isHermitian.apply j i).symm
  have q : ExchangeRead.shifted F ρ t i j * ρ j i =
      (ρ i j*conj (ρ i j)) * spin ((F i-F j)*t) := by
    rw [ExchangeRead.shifted,rotate,ExchangeRead.phase,ExchangeRead.phase,u,
      ToneRead.conj_spin,sub_mul,sub_eq_add_neg,ToneRead.add]
    ring
  rw [q,Complex.mul_conj,Complex.re_ofReal_mul,Complex.normSq_eq_norm_sq,
    (ToneRead.components _).1]

theorem overlap (h : State ρ) (F : Z → ℝ) (s : ℝ) (k : ℕ) :
    PhaseCircle.moment (mass ρ) (gap F s) k =
      (ExchangeRead.shifted F ρ (2*k*s) * ρ).trace.re := by
  simp only [PhaseCircle.moment,Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Complex.re_sum,term h,mass,gap,ExchangeRead.angle]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 2
  ring

theorem moments (h : State ρ) (F : Z → ℝ) (s : ℝ) (k : ℕ) :
    0 ≤ PhaseCircle.moment (mass ρ) (gap F s) k := by
  rw [overlap h]
  have q : State (ExchangeRead.shifted F ρ (2*k*s)) :=
    ExchangeRead.rotate_state h (fun _ => ToneRead.unit _)
  exact (ProgramPacking.trace_product q.positive h.positive).1

end ClockNetwork.ExchangeLimit
