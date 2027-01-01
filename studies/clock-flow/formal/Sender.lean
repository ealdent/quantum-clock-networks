import ClockFlow.BoostPrice
import ClockFlow.QuantumReader

/-! The two possible centers for the boosts are the corners at the
writer's ends. Use the one with smaller modular drift. -/
noncomputable section
namespace ClockFlow.Broadcast
open Finset Module
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype D] [DecidableEq D]
open Real Set Wedge
variable {a b c d m r s t R T w F : ℝ} {k : ℕ}
  {M : ℝ → ℝ → Set (End ℝ E)} {X : Block D E} {W : Fin k → Block D E}
  {v : Fin k → E} {x : E}

open MeasureTheory
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem cheap_end (h : debit μ + debit ν = 2*(2*π)*m) :
    debit μ ≤ 2*π*m ∨ debit ν ≤ 2*π*m := by
  by_contra! c
  linarith [c.1,c.2]

def fine (r m : ℝ) := r*(1+r/(4*π))*m

theorem fine_nonneg (y : 0 ≤ r) (h : 0 ≤ m) : 0 ≤ fine r m := by unfold fine; positivity

theorem priced (j : 0 ≤ m) (h : 2*|s| ≤ r) : toll s*m ≤ fine r m := by
  apply mul_le_mul_of_nonneg_right _ j
  apply mul_le_mul h _ (by positivity) (by linarith [abs_nonneg s])
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (by positivity : 0<2*π) (by positivity : 0<4*π)]
  nlinarith [mul_le_mul_of_nonneg_right h pi_pos.le]

theorem Readers.energy [Nonempty D] (p : Readers M X W v x a b c d r F) (h : 0<k)
    (z : 0 ≤ m) (u : Tomita μ) (cost : debit μ ≤ 2*π*m)
    (phase : ∀ i, ‖v i-x‖^2 = ∫ t, 2*(1-cos (rapidity r i/(2*π)*t)) ∂μ) :
    F ≤ (Fintype.card D:ℝ)⁻¹+(1-(Fintype.card D:ℝ)⁻¹)/k+√(fine (((k:ℝ)-1)*r) m) := by
  apply p.fraction h
  intro i
  apply Real.le_sqrt_of_sq_le
  rw [phase]
  exact (u.motion cost _).trans (priced z (reach p.pos i))

end ClockFlow.Broadcast
