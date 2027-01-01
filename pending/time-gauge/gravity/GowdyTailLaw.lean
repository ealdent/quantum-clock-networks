import GowdyTailSlot

/-! # Asymptotic one-site probabilities on every vector

The event may change with the site. Approximation by finite sums gives
a bound uniform over all Borel subsets of the selected quadrature pair.
-/
noncomputable section
namespace ADM.Gowdy.Position₂
open MeasureTheory Set Filter Product Weyl
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 205000

private theorem formal_inner (a : Formal h) {i : ℕ} (hi : a.support.sup level ≤ i)
    {B : Set (ℝ × ℝ)} (hb : MeasurableSet B) :
    ⟪siteEvent i hb (embed h a),siteEvent i hb (embed h a)⟫_ℂ =
      ⟪embed h a,embed h a⟫_ℂ * (‖Position.mask hb vacuum₂‖:ℂ)^2 := by
  rw [embed_sum,map_sum]
  simp only [sum_inner,inner_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun g hg => ?_
  have h₁ := (Finset.le_sup (f := level) hf).trans hi
  have h₂ := (Finset.le_sup (f := level) hg).trans hi
  rw [map_smul,map_smul,inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,
    inserted_inner i hb g f h₂ h₁]
  ring

theorem formal_norm (a : Formal h) {i : ℕ} (hi : a.support.sup level ≤ i)
    {B : Set (ℝ × ℝ)} (hb : MeasurableSet B) :
    ‖siteEvent i hb (embed h a)‖ = ‖embed h a‖ * ‖Position.mask hb vacuum₂‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  have he := formal_inner a hi hb
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
  rw [mul_pow]
  apply Complex.ofReal_injective
  push_cast
  exact he

theorem uniform_tail (x : Space h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ (B : Set (ℝ × ℝ)) (hb : MeasurableSet B),
      |‖siteEvent i hb x‖ - ‖x‖ * ‖Position.mask hb vacuum₂‖| < ε := by
  obtain ⟨a,ha⟩ := (embed_dense h).exists_dist_lt x (half_pos hε)
  filter_upwards [eventually_ge_atTop (a.support.sup level)] with i hi
  intro B hb
  have hm : ‖Position.mask hb vacuum₂‖ ≤ 1 := (mask_bound _ _).trans_eq vacuum₂_norm
  have h₁ := abs_norm_sub_norm_le (siteEvent i hb x) (siteEvent i hb (embed h a))
  rw [← map_sub,formal_norm a hi hb] at h₁
  have h₂ := (h₁.trans (siteEvent_bound i hb (x-embed h a)))
  have h₃ : |‖embed h a‖ * ‖Position.mask hb vacuum₂‖ - ‖x‖ * ‖Position.mask hb vacuum₂‖| ≤
      ‖x-embed h a‖ := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (norm_nonneg _),abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) hm).trans (abs_norm_sub_norm_le _ _)
  rw [dist_eq_norm] at ha
  exact (abs_sub_le _ _ _).trans_lt ((add_le_add h₂ h₃).trans_lt (by linarith))

theorem baseline (B : Set (ℝ × ℝ)) (hb : MeasurableSet B) (x : Space h) :
    Tendsto (fun i => ‖siteEvent i hb x‖^2) atTop (𝓝 (‖x‖^2 * (born vacuum₂).real B)) := by
  have he : (born vacuum₂).real B = ‖Position.mask hb vacuum₂‖^2 := by
    rw [Measure.real,born,Position.born_apply _ hb,ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [he,← mul_pow]
  refine Tendsto.pow ?_ 2
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [uniform_tail x hε] with i hi
  rw [Real.dist_eq]
  exact hi B hb

#print axioms formal_norm
#print axioms uniform_tail
#print axioms baseline
end ADM.Gowdy.Position₂
