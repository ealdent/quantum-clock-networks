import SplitSqueezeClockBase

/-! # Return probabilities of finite ADM pulses over every uniform squeeze -/
noncomputable section
namespace ADM.Split.Squeeze.Band
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
open Cost
variable {j : ℕ}
open scoped InnerProductSpace ComplexConjugate
open LocalPulse

/-- The two-sided bounds share constants across all grids, widths and offsets. -/
theorem clock_bounds :
    ∃ a B T : ℝ, 0 < a ∧ 0 < B ∧ 0 < T ∧
    ∀ (j : ℕ), 20 ≤ j → ∀ (d r e t : ℝ), d ≠ 0 →
      let s := t * frequency (W.index j) d r
      (|s| ≤ T → a * s^2 ≤ 1 - survival j d r e t) ∧
      1 - survival j d r e t ≤ B * s^2 := by
  obtain ⟨b,C,hb,hC,h⟩ := moments
  refine ⟨b^2/4,C,time b C,by positivity,hC,time_pos hb hC,?_⟩
  intro j hj d r e t hd
  obtain ⟨h₁,h₂⟩ := h j hj d r hd
  rw [survival_eq j hd]
  exact ⟨fun hs => short_loss (self j d r) ground_unit
     (centered (show 10 ≤ j by omega) _ _) hb hC h₁ h₂ hs,
    sub_le_comm.mpr (return_lower_second (self j d r) ground_unit h₂ _)⟩

theorem survival_le_one (j : ℕ) {d : ℝ} (hd : d ≠ 0) (r e t : ℝ) :
    survival j d r e t ≤ 1 := by
  rw [survival_eq j hd]
  refine pow_le_one₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans ?_)
  rw [evolve_norm (self j d r),ground_unit,mul_one]

theorem survival_zero (j : ℕ) {d : ℝ} (hd : d ≠ 0) (r e : ℝ) :
    survival j d r e 0 = 1 := by
  rw [survival_eq j hd,zero_mul,evolve_zero,inner_self_eq_norm_sq_to_K,ground_unit,
    RCLike.ofReal_one,one_pow,norm_one,one_pow]

/-- A fixed loss of return probability occurs at a time tending to zero even
for the slowest uniform squeezes. This is an existence assertion within
a shrinking interval, allowing recurrences at later times. -/
theorem loss_witness :
    ∃ T δ : ℝ, 0 < T ∧ 0 < δ ∧ ∀ (j : ℕ), 20 ≤ j →
      ∀ (d r : ℝ), 0 < d → 0 < r →
        ∃ t : ℝ, 0 < t ∧ t ≤ T / speed (W.index j) (d^2*r) ∧
          ∀ e : ℝ, survival j d r e t ≤ 1 - δ := by
  obtain ⟨a,_,T,ha,_,hT,H⟩ := clock_bounds
  refine ⟨T,a*T^2,hT,by positivity,?_⟩
  intro j hj d r hd hr
  have hp := frequency_pos (W.index j) hd.ne' hr
  refine ⟨T / frequency (W.index j) d r,by positivity,?_,?_⟩
  · exact div_le_div_of_nonneg_left hT.le
      (speed_pos _ (by positivity)) (speed_le (W.index j) hd hr rfl)
  intro e
  have h := H j hj d r e (T / frequency (W.index j) d r) hd.ne'
  dsimp only at h
  rw [div_mul_cancel₀ _ hp.ne'] at h
  exact le_sub_comm.mp (h.1 (abs_of_pos hT).le)

#print axioms clock_bounds
#print axioms survival_le_one
#print axioms survival_zero
#print axioms loss_witness

end ADM.Split.Squeeze.Band
