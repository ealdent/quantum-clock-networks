import GowdyWeylProjective

/-! # Exact one-mode criterion for the countable tensor product

The real positive phase convention minimizes the per-mode deficit.
Square summability of the antilinear coefficients is equivalent to
summability of this deficit on an arbitrary family of canonical planes.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

open UV

def weight (M : Step) := Real.sqrt (1 / ‖M.alpha‖)

variable (M : Step) (h : M.det = 1)
include h

theorem weight_pos : 0 < weight M := Real.sqrt_pos.mpr (one_div_pos.mpr (alpha_pos M h))

theorem weight_le_one : weight M ≤ 1 := by
  have hi := norm_inner_le_norm (𝕜 := ℂ) vacuum (U M h vacuum)
  simpa only [vacuum_positive,LinearIsometryEquiv.norm_map,vacuum_norm,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using hi

theorem weight_fourth : ‖M.beta‖^2 * weight M^4 = 1 - weight M^4 := by
  have ha := alpha_pos M h
  rw [weight,show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (one_div_nonneg.mpr ha.le)]
  have hc := M.canonical_relation
  rw [h] at hc
  field_simp
  linear_combination -hc

theorem weight_deficit : 1 - weight M ≤ ‖M.beta‖^2 / 4 := by
  have hp := (weight_pos M h).le
  have hu := weight_le_one M h
  have hr : 4 * weight M^4 ≤ 1+weight M+weight M^2+weight M^3 := by
    have hg (j : ℕ) (hj : j ≤ 4) := pow_le_pow_of_le_one hp hu hj
    have hv := hg 1 (by decide)
    rw [pow_one] at hv
    linarith [pow_le_one₀ (n := 4) hp hu,hg 2 (by decide),hg 3 (by decide)]
  have he := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hu)
  apply le_of_mul_le_mul_right _ (pow_pos (weight_pos M h) 4)
  linarith only [weight_fourth M h,he]

theorem beta_le_deficit (hw : 1/2 ≤ weight M) :
    ‖M.beta‖^2 ≤ 64 * (1 - weight M) := by
  have hp := (weight_pos M h).le
  have hu := weight_le_one M h
  have hr : 1+weight M+weight M^2+weight M^3 ≤ 4 := by
    linarith [pow_le_one₀ (n := 2) hp hu,pow_le_one₀ (n := 3) hp hu]
  have he := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hu)
  have hs := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hw 4) (sq_nonneg ‖M.beta‖)
  linarith only [weight_fourth M h,he,hs]

theorem phase_deficit (A : Unitary) (hc : Implements M A) :
    1 - weight M ≤ 1 - (⟪vacuum,A vacuum⟫_ℂ).re := by
  have he : weight M = ‖⟪vacuum,A vacuum⟫_ℂ‖ := by
    rw [weight,← overlap_invariant M h A hc,Real.sqrt_sq (norm_nonneg _)]
  rw [he]
  exact sub_le_sub_left (Complex.re_le_norm _) _

section
omit h
variable {ι : Type*} (m : ι → Step) (hm : ∀ i, (m i).det = 1)
include hm

theorem deficit_iff :
    Summable (fun i => 1 - weight (m i)) ↔ Summable (fun i => ‖(m i).beta‖^2) := by
  constructor
  · intro hs
    refine Summable.of_norm_bounded_eventually (hs.mul_left 64) ?_
    filter_upwards [hs.tendsto_cofinite_zero.eventually (gt_mem_nhds
      (by norm_num : (0:ℝ) < 1/2))] with i hi
    change 1 - weight (m i) < 1/2 at hi
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact beta_le_deficit _ (hm i) (by linarith)
  · intro hs
    exact Summable.of_nonneg_of_le (fun i => sub_nonneg.mpr (weight_le_one _ (hm i)))
      (fun i => weight_deficit _ (hm i)) (hs.div_const 4)

/-- Permitting arbitrary scalar phases cannot rescue a nonsummable family. -/
theorem exists_summable_iff :
    (∃ A : ι → Unitary, (∀ i, Implements (m i) (A i)) ∧
      Summable (fun i => 1 - (⟪vacuum,A i vacuum⟫_ℂ).re)) ↔
      Summable (fun i => ‖(m i).beta‖^2) := by
  rw [← deficit_iff m hm]
  constructor
  · rintro ⟨A,ha,hs⟩
    exact Summable.of_nonneg_of_le (fun i => sub_nonneg.mpr (weight_le_one _ (hm i)))
      (fun i => phase_deficit _ (hm i) _ (ha i)) hs
  · intro hs
    refine ⟨fun i => U (m i) (hm i),fun i => covariance _ _,?_⟩
    simp only [vacuum_positive,Complex.ofReal_re]
    exact hs

end

#print axioms weight_deficit
#print axioms deficit_iff
#print axioms exists_summable_iff
end ADM.Gowdy.Weyl
