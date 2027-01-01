import TorusChargeEscapeRepair

/-! # Finite balanced centers approaching every label from inside its power bound -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

namespace Escape

/-- A finite balanced center. Nonzero targets stay nonzero and leave
strict slack under the target power whenever that power is defined by a sum. -/
structure Center (α β : Labels) : Prop where
  balanced : Balanced β
  finite : (Function.support β).Finite
  zero_iff : β = 0 ↔ α = 0
  below : SquareSummable α → α ≠ 0 → power β < power α

variable {α β : Labels}

theorem Center.support (h : Center α β) : ∀ i, i ∉ h.finite.toFinset → β i = 0 := by
  intro i hi
  by_contra hn
  exact hi (h.finite.mem_toFinset.mpr hn)

theorem Center.summable (h : Center α β) : SquareSummable β :=
  Capped.squareSummable h.support

theorem Center.power_le (h : Center α β) (ha : SquareSummable α) : power β ≤ power α := by
  by_cases hn : α = 0
  · rw [h.zero_iff.mpr hn, hn]
  · exact (h.below ha hn).le

/-- Shrink the observed section before balancing. The original finite
partial sum itself supplies enough budget, even for finite-support targets. -/
theorem scaled_center (R : Finset AllMode) {i : AllMode} (hi : i ∈ R) (hi' : α i ≠ 0)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ β : Labels, Center α β ∧ ∀ j ∈ R, β j = r • α j := by
  have hp : 0 < ∑ j ∈ R, ‖α j‖ ^ 2 :=
    (sq_pos_of_pos (norm_pos_iff.mpr hi')).trans_le
      (Finset.single_le_sum (f := fun j => ‖α j‖ ^ 2) (fun _ _ => sq_nonneg _) hi)
  have hlt : ∑ j ∈ R, ‖(r • α) j‖ ^ 2 < ∑ j ∈ R, ‖α j‖ ^ 2 := by
    simp only [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
    exact mul_lt_of_lt_one_left hp (by nlinarith)
  obtain ⟨β, T, hb, he, hs, hc, _⟩ := exists_extension R (r • α) hlt
  refine ⟨β, ⟨hb, ?_, ?_, fun ha _ => hc.trans_le
    (ha.sum_le_tsum R (fun _ _ => sq_nonneg _))⟩, he⟩
  · exact T.finite_toSet.subset fun j hj => by
      by_contra hn
      exact hj (hs j hn)
  · have hα : α ≠ 0 := fun h => hi' (congrFun h i)
    have hβ : β ≠ 0 := by
      intro h
      have hn : β i ≠ 0 := by
        rw [he i hi, Pi.smul_apply]
        exact smul_ne_zero hr.ne' hi'
      exact hn (congrFun h i)
    exact iff_of_false hβ hα

def inward (n : ℕ) := 1 - tolerance n / 2

theorem inward_bounds (n : ℕ) : 0 < inward n ∧ inward n < 1 := by
  have ht : tolerance n ≤ 1 := by
    rw [tolerance, div_le_iff₀ (by positivity)]
    simp
  unfold inward
  constructor <;> linarith [tolerance_pos n]

theorem inward_limit : Tendsto inward atTop (𝓝 1) := by
  simpa [inward] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tolerance_zero.div_const 2)

end Escape

open Escape

/-- Balanced finite labels are sequentially dense in the full product.
Every nonzero square-summable target can be approached strictly from within
its power budget. No summability of the target charges is required. -/
theorem exists_balanced_approximation (α : Labels) :
    ∃ β : ℕ → Labels, Tendsto β atTop (𝓝 α) ∧ ∀ n, Center α (β n) := by
  by_cases hn : α = 0
  · subst α
    exact ⟨fun _ => 0, tendsto_const_nhds, fun _ =>
      ⟨fun _ => hasSum_zero.congr_fun fun _ => by simp [paired],
        by simp, Iff.rfl, fun _ h => (h rfl).elim⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  obtain ⟨R, hR⟩ := exists_seq_tendsto (atTop : Filter (Finset AllMode))
  choose β hb he using fun n =>
    scaled_center (insert i (R n)) (Finset.mem_insert_self _ _) hi
      (inward_bounds n).1 (inward_bounds n).2
  refine ⟨β, tendsto_pi_nhds.mpr ?_, hb⟩
  intro j
  have ht : Tendsto (fun n => inward n • α j) atTop (𝓝 (α j)) := by
    simpa using inward_limit.smul (tendsto_const_nhds (x := α j))
  refine ht.congr' ?_
  filter_upwards [hR.eventually (eventually_ge_atTop ({j} : Finset AllMode))] with n hj
  exact (he n j (Finset.mem_insert_of_mem (hj (Finset.mem_singleton_self _)))).symm

namespace Escape

/-- A square-summable label viewed in the one-particle Hilbert space. -/
def asL2 (α : Labels) (ha : SquareSummable α) : ↥(ℓ²(AllMode, ℂ)) :=
  ⟨α, memℓp_gen (by simpa using ha)⟩

theorem norm_sum (x : ↥(ℓ²(AllMode, ℂ))) :
    HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) x

theorem asL2_norm (α : Labels) (ha : SquareSummable α) :
    ‖asL2 α ha‖ ^ 2 = power α := (norm_sum (asL2 α ha)).tsum_eq.symm

/-- Coordinate convergence under the target's own power bound forces
strong convergence. Finite partial sums bound the norm of the sum from
below, and the parallelogram identity bounds the distance from above. -/
theorem strong {α : Labels} {β : ℕ → Labels} (ha : SquareSummable α)
    (hb : ∀ n, SquareSummable (β n)) (ht : Tendsto β atTop (𝓝 α))
    (hp : ∀ n, power (β n) ≤ power α) :
    Tendsto (fun n => asL2 (β n) (hb n)) atTop (𝓝 (asL2 α ha)) := by
  let a := asL2 α ha
  let b (n : ℕ) := asL2 (β n) (hb n)
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  have he : ‖a + a‖ ^ 2 = 4 * ‖a‖ ^ 2 := by
    have h := parallelogram_law_with_norm ℂ a a
    rw [sub_self, norm_zero] at h
    nlinarith only [h]
  have hs : HasSum (fun i => ‖α i + α i‖ ^ 2) (4 * ‖a‖ ^ 2) := by
    rw [← he]
    exact norm_sum (a + a)
  obtain ⟨R, hR⟩ := (hs.eventually (lt_mem_nhds (sub_lt_self _ (sq_pos_of_pos hε)))).exists
  have htR : Tendsto (fun n => ∑ i ∈ R, ‖β n i + α i‖ ^ 2) atTop
      (𝓝 (∑ i ∈ R, ‖α i + α i‖ ^ 2)) :=
    tendsto_finset_sum _ fun i _ => ((tendsto_pi_nhds.mp ht i).add_const (α i)).norm.pow 2
  filter_upwards [htR.eventually (lt_mem_nhds hR)] with n hn
  have hu : ∑ i ∈ R, ‖β n i + α i‖ ^ 2 ≤ ‖b n + a‖ ^ 2 :=
    ((norm_sum (b n + a)).summable.sum_le_tsum R (fun _ _ => sq_nonneg _)).trans_eq
      (norm_sum (b n + a)).tsum_eq
  have hl : 4 * ‖a‖ ^ 2 - ε ^ 2 < ‖b n + a‖ ^ 2 := lt_of_lt_of_le hn hu
  have hle : ‖b n‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [asL2_norm, asL2_norm]
    exact hp n
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  change ‖b n - a‖ < ε
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  nlinarith only [hl, hle, parallelogram_law_with_norm ℂ (b n) a]

end Escape

/-- The same approximation is dense in ℓ² norm on the square-summable
subspace. The strict power bound for nonzero targets is part of Center. -/
theorem exists_balanced_l2 (α : Labels) (ha : SquareSummable α) :
    ∃ x : ℕ → ↥(ℓ²(AllMode, ℂ)), Tendsto x atTop (𝓝 (asL2 α ha)) ∧
      ∀ n, Center α (x n) := by
  obtain ⟨β, ht, hb⟩ := exists_balanced_approximation α
  exact ⟨_, strong ha (fun n => (hb n).summable) ht (fun n => (hb n).power_le ha), hb⟩

#print axioms scaled_center
#print axioms exists_balanced_approximation
#print axioms Escape.strong
#print axioms exists_balanced_l2
end ADM.Quantum.AntiWick.Infinite.Packet
