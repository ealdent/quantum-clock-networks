import SliceBranchBorn

/-! # The complete finite outcome law and bounded postprocessing -/
noncomputable section
namespace ADM.Slice.Branch
open ADM.Quantum.Osgood.Pair
open ADM.Quantum.AntiWick.Infinite (End)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

private theorem variation {ι : Type} [Fintype ι] (d : ι → ℝ) {R : ℝ}
    (h : ∀ T : Finset ι, |∑ k ∈ T, d k| ≤ R) : ∑ k, |d k| ≤ 2 * R := by
  classical
  let S := Finset.univ.filter fun k => 0 ≤ d k
  have hp : ∑ k ∈ S, |d k| = ∑ k ∈ S, d k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact abs_of_nonneg (Finset.mem_filter.mp hk).2
  have hn : ∑ k ∈ Sᶜ, |d k| = -(∑ k ∈ Sᶜ, d k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => abs_of_neg ?_
    exact lt_of_not_ge fun he =>
      Finset.mem_compl.mp hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  rw [← Finset.sum_add_sum_compl S, hp, hn, two_mul]
  exact add_le_add (abs_le.mp (h S)).2 (by linarith only [(abs_le.mp (h Sᶜ)).1])

variable {K : End} {n : ℕ} {x y : Sample.Hilbert} {α β : ℂ} {ε : ℝ}

/-- Twice the usual total variation distance when the input is a unit vector.
No outcome-count factor enters the estimate. -/
theorem sample_variation (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (S : Finset (Fin (n+1)))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : 1-ε ≤ Sample.ev x (Sample.event K n S))
    (hn : Sample.ev y (Sample.event K n S) ≤ ε) :
    ∑ k, |Sample.prob K n (normalized (α • x + β • y)) k -
      (‖α‖^2 * Sample.prob K n x k + ‖β‖^2 * Sample.prob K n y k)| ≤ 4 * Real.sqrt ε := by
  rw [show 4 * Real.sqrt ε = 2 * (2 * Real.sqrt ε) by ring]
  apply variation
  intro T
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Sample.event_born,← Sample.event_born,← Sample.event_born]
  exact sample_mix ha hc S hx hy hw hp hn T

/-- Any bounded real statistic of the output, including a decoded time.
The constant is independent of the resolution and the relative phase. -/
theorem sample_statistic (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (S : Finset (Fin (n+1)))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : 1-ε ≤ Sample.ev x (Sample.event K n S))
    (hn : Sample.ev y (Sample.event K n S) ≤ ε)
    (f : Fin (n+1) → ℝ) {B : ℝ} (hf : ∀ k, |f k| ≤ B) :
    let mean := fun v => ∑ k, f k * Sample.prob K n v k
    |mean (normalized (α • x + β • y)) - (‖α‖^2 * mean x + ‖β‖^2 * mean y)| ≤
      B * (4 * Real.sqrt ε) := by
  let d := fun k => Sample.prob K n (normalized (α • x + β • y)) k -
    (‖α‖^2 * Sample.prob K n x k + ‖β‖^2 * Sample.prob K n y k)
  have hB := (abs_nonneg _).trans (hf 0)
  dsimp only
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine le_trans (b := |∑ k, f k * d k|) ?_ ?_
  · apply le_of_eq
    apply congrArg abs
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold d
    ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sample_variation ha hc S hx hy hw hp hn) hB)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hf k) (abs_nonneg (d k))

#print axioms sample_variation
#print axioms sample_statistic
end ADM.Slice.Branch
