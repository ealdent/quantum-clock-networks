import TorusGravitonSampleBound
import TorusOsgoodLimit

/-! # Uniform concentration for any real branch signal and event family -/
noncomputable section
namespace ADM.Slice.Branch
open Filter
open scoped Topology InnerProductSpace
open ADM.Quantum.Osgood (UniformZero)
open ADM.Quantum.Osgood.Pair
open ADM.Quantum.AntiWick.Infinite (End)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1250000

variable {α ε D : ℝ}

section Finite
variable {K : End} {n : ℕ} {x : Sample.Hilbert} {v : ℝ} {S : Finset (Fin (n+1))}

/-- A statement about the actual Born weight of an arbitrary event. -/
theorem outside_loss (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hα : 0 < α)
    (hs : ∀ k, |Sample.raw n k - v| < α → k ∉ S) :
    α^2 * Sample.ev x (Sample.event K n S) ≤ Sample.loss K n x v := by
  rw [Sample.event_born,Sample.loss,Finset.mul_sum]
  refine (Finset.sum_le_sum (s:=S) (g:=fun k =>
    (Sample.raw n k - v)^2 * Sample.prob K n x k) fun k hk => ?_).trans ?_
  · have he : α ≤ |Sample.raw n k - v| := le_of_not_gt fun h => hs k h hk
    apply mul_le_mul_of_nonneg_right _ (Sample.prob_nonneg ha hc n x k)
    simpa only [sq_abs] using pow_le_pow_left₀ hα.le he 2
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
      mul_nonneg (sq_nonneg _) (Sample.prob_nonneg ha hc n x k)

theorem event_complement (K : End) (S : Finset (Fin (n+1))) (hx : ‖x‖ = 1) :
    Sample.ev x (Sample.event K n Sᶜ) = 1 - Sample.ev x (Sample.event K n S) := by
  rw [Sample.event_born,Sample.event_born,eq_sub_iff_add_eq,add_comm,
    Finset.sum_add_sum_compl,Sample.prob_sum,hx,one_pow]

theorem avoid_bound (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    (hn : 0 < n) (hx : ‖x‖ = 1) (hα : 0 < α)
    (hs : ∀ k, |Sample.raw n k - v| < α → k ∉ S) :
    α^2 * Sample.ev x (Sample.event K n S) ≤ ‖K x - (v:ℂ) • x‖^2 + 1/(n:ℝ) :=
  (outside_loss ha hc hα hs).trans (Sample.loss_bound ha hn hx v)

theorem capture_bound (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    (hn : 0 < n) (hx : ‖x‖ = 1) (hα : 0 < α)
    (hs : ∀ k, |Sample.raw n k - v| < α → k ∈ S) :
    α^2 * (1 - Sample.ev x (Sample.event K n S)) ≤ ‖K x - (v:ℂ) • x‖^2 + 1/(n:ℝ) := by
  rw [← event_complement K S hx]
  exact avoid_bound ha hc hn hx hα fun k hk h => Finset.mem_compl.mp h (hs k hk)

end Finite

variable {K : ℝ → End} {n : ℝ → ℕ} {x : ℝ → ℝ → Sample.Hilbert} {f : ℝ → ℝ}

/-- The vanishing residual and diverging resolution control the entire quadratic
loss. No smoothness, monotonicity or boundedness of the signal is assumed. -/
theorem loss_uniform (ha : ∀ h > 0, IsSelfAdjoint (K h))
    (hc : ∀ h > 0, ‖K h‖ ≤ 1)
    (hn : Tendsto n (𝓝[>] 0) atTop)
    (hx : ∀ h > 0, ∀ t : ℝ, |t| ≤ D → ‖x h t‖ = 1)
    (hr : UniformZero (𝓝[>] 0) D (fun h t => ‖K h (x h t) - (f t : ℂ) • x h t‖)) :
    UniformZero (𝓝[>] 0) D (fun h t => Sample.loss (K h) (n h) (x h t) (f t)) := by
  intro δ hδ
  have he := half_pos hδ
  have hn' := tendsto_one_div_atTop_nhds_zero_nat.comp hn
  filter_upwards [self_mem_nhdsWithin,hn.eventually (eventually_gt_atTop 0),
    hn'.eventually (gt_mem_nhds he),hr _ (Real.sqrt_pos.mpr he)] with h hh hp hi hs t ht
  have hr' := hs t ht
  rw [abs_of_nonneg (norm_nonneg _)] at hr'
  have hu := pow_lt_pow_left₀ hr' (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt he.le] at hu
  have hl : 0 ≤ Sample.loss (K h) (n h) (x h t) (f t) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
      (Sample.prob_nonneg (ha h hh) (hc h hh) _ _ _)
  rw [abs_of_nonneg hl]
  exact (Sample.loss_bound (ha h hh) hp (hx h hh t ht) _).trans_lt
    ((add_lt_add hu hi).trans_eq (add_halves _))

/-- The cutoff in h is simultaneous in time and in the choice of excluded set. -/
theorem avoid (ha : ∀ h > 0, IsSelfAdjoint (K h)) (hc : ∀ h > 0, ‖K h‖ ≤ 1)
    (hn : Tendsto n (𝓝[>] 0) atTop)
    (hx : ∀ h > 0, ∀ t : ℝ, |t| ≤ D → ‖x h t‖ = 1)
    (hr : UniformZero (𝓝[>] 0) D (fun h t => ‖K h (x h t) - (f t : ℂ) • x h t‖))
    (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ D → ∀ S : Finset (Fin (n h+1)),
      (∀ k, |Sample.raw (n h) k - f t| < α → k ∉ S) →
      Sample.ev (x h t) (Sample.event (K h) (n h) S) ≤ ε := by
  have hp := sq_pos_of_pos hα
  filter_upwards [self_mem_nhdsWithin,loss_uniform ha hc hn hx hr _ (mul_pos hp hε)]
    with h hh hu t ht S hs
  apply (mul_le_mul_iff_right₀ hp).mp
  exact (outside_loss (ha h hh) (hc h hh) hα hs).trans
    ((le_abs_self _).trans (hu t ht).le)

/-- Every event containing the raw open α-band has probability at least 1−ε.
The range of the calibrated signal can vary with time without any regularity. -/
theorem capture (ha : ∀ h > 0, IsSelfAdjoint (K h)) (hc : ∀ h > 0, ‖K h‖ ≤ 1)
    (hn : Tendsto n (𝓝[>] 0) atTop)
    (hx : ∀ h > 0, ∀ t : ℝ, |t| ≤ D → ‖x h t‖ = 1)
    (hr : UniformZero (𝓝[>] 0) D (fun h t => ‖K h (x h t) - (f t : ℂ) • x h t‖))
    (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ D → ∀ S : Finset (Fin (n h+1)),
      (∀ k, |Sample.raw (n h) k - f t| < α → k ∈ S) →
      1-ε ≤ Sample.ev (x h t) (Sample.event (K h) (n h) S) := by
  filter_upwards [self_mem_nhdsWithin,avoid ha hc hn hx hr hα hε] with h hh hu t ht S hs
  have he := hu t ht Sᶜ fun k hk h => Finset.mem_compl.mp h (hs k hk)
  rw [event_complement _ _ (hx h hh t ht)] at he
  linarith only [he]

#print axioms outside_loss
#print axioms avoid_bound
#print axioms capture_bound
#print axioms loss_uniform
#print axioms avoid
#print axioms capture
end ADM.Slice.Branch
