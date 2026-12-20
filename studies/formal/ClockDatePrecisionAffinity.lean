import Formal.ClockDateReaderSchedule

/-!
Weight the phase error by the actual populations. If an event was certain before the phase change, its failure probability is at most the weighted second moment of the phase change.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DatePrecision
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open BandClock (band Site atom)
variable {d r m D : ℕ} {F L : Z → ℝ} {s : ℝ}
open Real
open ScheduleGap (leakage)
open QuadraticLadder (bow left Freq)
open ExchangeRead (shifted)
open PhaseAccuracy (twist)
variable {G : Z → ℝ} {t : ℝ} {u : Z → ℂ}


theorem affinity (g : Effect T) (h : State ρ) (F : Z → ℝ) :
    1 - (∑ i, F i ^ 2 * (ρ i i).re)/2 ≤
      DualTone.affinity (probability T ρ) (probability T (rotate (twist F) ρ)) := by
  obtain ⟨v,a⟩ := ProgramPacking.rays h.positive
  have b := ExchangeRead.rotate_state h (PhaseAccuracy.unit F)
  have e : rotate (twist F) ρ = ∑ k, ray (twist F * v k) := by
    rw [a,PhaseAccuracy.rotate_sum]
  refine le_trans ?_ (PhaseAccuracy.ensemble g v (fun k => twist F * v k) h b a e)
  have w := PhaseAccuracy.mass (a ▸ h : State (∑ k, ray (v k)))
  have z (i : Z) : (ρ i i).re = ∑ k, Complex.normSq (v k i) := by
    simp [a,Matrix.sum_apply,ray,Matrix.vecMulVec_apply,Complex.mul_conj]
  simp only [z,mul_sum]
  rw [sum_comm,← w,sum_div,← sum_sub_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [PhaseAccuracy.overlap,weight,sum_div,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [twist,(ToneRead.components _).1]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right one_sub_sq_div_two_le_cos (Complex.normSq_nonneg _))

theorem certain (g : Effect T) (h : State ρ) (w : probability T ρ = 1) (F : Z → ℝ) :
    1-probability T (rotate (twist F) ρ) ≤ ∑ i, F i ^ 2 * (ρ i i).re := by
  have y := affinity g h F
  rw [w,DualTone.affinity] at y
  simp only [sqrt_one,sub_self,sqrt_zero,one_mul,zero_mul,add_zero] at y
  have z := PhaseAccuracy.valid (ExchangeRead.rotate_state h (PhaseAccuracy.unit F)) g
  linarith only [y,sq_sqrt z.1,sq_nonneg (1-√(probability T (rotate (twist F) ρ)))]

end ClockNetwork.DatePrecision
