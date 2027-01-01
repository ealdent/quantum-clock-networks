import SplitSqueezeClock

/-! # Exact criterion for staying close to the vacuum over a whole interval -/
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

variable {α : Type*} {l : Filter α} {J : α → ℕ} {d r e T η : α → ℝ}

/-- Uniform return over the entire interval, so one recurrence cannot pass the test. -/
def Returns (l : Filter α) (J : α → ℕ) (d r e T : α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t : ℝ, 0 ≤ t → t ≤ T i →
    1 - survival (J i) (d i) (r i) (e i) t < ε

theorem returns_iff (hJ : Tendsto J l atTop) (hd : ∀ᶠ i in l, 0 < d i)
    (hr : ∀ᶠ i in l, 0 < r i) (hT : ∀ᶠ i in l, 0 ≤ T i) :
    Returns l J d r e T ↔
      Tendsto (fun i => T i * frequency (W.index (J i)) (d i) (r i)) l (𝓝 0) := by
  obtain ⟨a,B,t₀,ha,hB,h₀,H⟩ := clock_bounds
  constructor
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε hε
    let x := min ε t₀
    have hx : 0 < x := lt_min hε h₀
    filter_upwards [hJ.eventually (eventually_ge_atTop 20),hd,hr,hT,
      h (a*x^2) (by positivity)] with i hi hdi hri hti hw
    have hf := frequency_pos (W.index (J i)) hdi.ne' hri
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hti hf.le)]
    by_contra! hb
    have hle := (div_le_iff₀ hf).mpr ((min_le_left ε t₀).trans hb)
    have b := (H (J i) hi (d i) (r i) (e i) (x / frequency (W.index (J i)) (d i) (r i)) hdi.ne').1
    rw [div_mul_cancel₀ _ hf.ne',abs_of_pos hx] at b
    exact (hw _ (div_nonneg hx.le hf.le) hle).not_ge (b (min_le_right _ _))
  · intro h ε hε
    have hb := (h.pow 2).const_mul B
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hb
    filter_upwards [hJ.eventually (eventually_ge_atTop 20),hd,hr,
      hb.eventually (gt_mem_nhds hε)] with i hi hdi hri hiB
    intro t ht hiT
    have hf := frequency_pos (W.index (J i)) hdi.ne' hri
    refine lt_of_le_of_lt ((H _ hi (d i) (r i) (e i) t hdi.ne').2) ?_
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg ht hf.le) (mul_le_mul_of_nonneg_right hiT hf.le) 2)
      hB.le) hiB

#print axioms returns_iff

end ADM.Split.Squeeze.Band
