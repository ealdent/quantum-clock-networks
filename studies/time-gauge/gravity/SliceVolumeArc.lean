import SliceSlopeFrame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Length of a periodic near-coincidence arc -/
noncomputable section
namespace ADM.Slice
open MeasureTheory Set
open scoped Real
set_option maxHeartbeats 600000

/-- Both real quadratures of one periodic coordinate. -/
def coneArc (x r : ℝ) : Set ℝ :=
  {y ∈ Icc 0 (2 * π) | |Real.sin x - Real.sin y| ≤ r ∧ |Real.cos x - Real.cos y| ≤ r}

private theorem cos_lower {x y r : ℝ} (hs : |Real.sin x - Real.sin y| ≤ r)
    (hc : |Real.cos x - Real.cos y| ≤ r) : 1 - r^2 ≤ Real.cos (x-y) := by
  have hu := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hs)).mpr hs
  have hv := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hc)).mpr hc
  rw [sq_abs] at hu hv
  rw [Real.cos_sub]
  linarith only [hu, hv, Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]

private theorem arc_dist {d r : ℝ} (hr : 0 ≤ r) (hd : |d| ≤ π)
    (hc : 1 - r^2 ≤ Real.cos d) : |d| ≤ π * r / Real.sqrt 2 := by
  have h : 2 / π^2 * d^2 ≤ r^2 := by
    linarith only [hc, Real.cos_le_one_sub_mul_cos_sq hd]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),mul_pow]
  linarith only [h]

/-- The ordinary interval and its two possible wraps. -/
private theorem arc_cases {x y r : ℝ} (hx : x ∈ Icc 0 (2*π)) (hr : 0 ≤ r)
    (hy : y ∈ coneArc x r) :
    let d := π*r / Real.sqrt 2
    |x-y| ≤ d ∨ y ≤ x+d-2*π ∨ x+2*π-d ≤ y := by
  have hc := cos_lower hy.2.1 hy.2.2
  by_cases hup : π < x-y
  · have h := arc_dist (d := x-y-2*π) hr
      (abs_le.mpr ⟨by linarith, by linarith [hx.2,hy.1.1,Real.pi_pos]⟩)
      (by simpa using hc)
    exact Or.inr (Or.inl (by linarith only [(abs_le.mp h).1]))
  by_cases hlo : x-y < -π
  · have h := arc_dist (d := x-y+2*π) hr
      (abs_le.mpr ⟨by linarith [hx.1,hy.1.2,Real.pi_pos], by linarith⟩)
      (by simpa using hc)
    exact Or.inr (Or.inr (by linarith only [(abs_le.mp h).2]))
  exact Or.inl (arc_dist hr (abs_le.mpr ⟨le_of_not_gt hlo,le_of_not_gt hup⟩) hc)

private theorem length_two {S : Set ℝ} {a b e f : ℝ} (h : S ⊆ Icc a b ∪ Icc e f)
    (hab : a ≤ b) (hef : e ≤ f) : volume.real S ≤ b-a + (f-e) := by
  refine (measureReal_mono h ((isCompact_Icc.union isCompact_Icc).measure_lt_top.ne)).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  rw [Real.volume_real_Icc_of_le hab, Real.volume_real_Icc_of_le hef]

/-- Wrapping preserves the total length bound, also for x at a marked endpoint
and for radius zero. -/
theorem coneArc_volume {x r : ℝ} (hx : x ∈ Icc 0 (2*π)) (hr : 0 ≤ r) :
    volume.real (coneArc x r) ≤ (2*π / Real.sqrt 2)*r := by
  let d := π*r / Real.sqrt 2
  have hd : 0 ≤ d := by unfold d; positivity
  rw [show 2*π / Real.sqrt 2 * r = 2*d by unfold d; ring]
  by_cases big : π ≤ d
  · have sub : coneArc x r ⊆ Icc 0 (2*π) := fun _ hy => hy.1
    refine (measureReal_mono sub isCompact_Icc.measure_lt_top.ne).trans ?_
    rw [Real.volume_real_Icc_of_le Real.two_pi_pos.le]
    linarith
  have cases' (y : ℝ) (hy : y ∈ coneArc x r) :
      |x-y| ≤ d ∨ y ≤ x+d-2*π ∨ x+2*π-d ≤ y := arc_cases hx hr hy
  by_cases low : x ≤ d
  · have sub : coneArc x r ⊆ Icc 0 (x+d) ∪ Icc (x+2*π-d) (2*π) := by
      intro y hy
      rcases cases' y hy with h | h | h
      · exact Or.inl ⟨hy.1.1, by linarith [(abs_le.mp h).1]⟩
      · exact Or.inl ⟨hy.1.1, by linarith [Real.pi_pos]⟩
      · exact Or.inr ⟨h, hy.1.2⟩
    refine (length_two sub (add_nonneg hx.1 hd) (by linarith)).trans ?_
    linarith
  by_cases high : 2*π ≤ x+d
  · have sub : coneArc x r ⊆ Icc (x-d) (2*π) ∪ Icc 0 (x+d-2*π) := by
      intro y hy
      rcases cases' y hy with h | h | h
      · exact Or.inl ⟨by linarith [(abs_le.mp h).2], hy.1.2⟩
      · exact Or.inr ⟨hy.1.1, h⟩
      · exact Or.inl ⟨by linarith [Real.pi_pos], hy.1.2⟩
    refine (length_two sub (by linarith [hx.2]) (by linarith)).trans ?_
    linarith
  have sub : coneArc x r ⊆ Icc (x-d) (x+d) := by
    intro y hy
    rcases cases' y hy with h | h | h
    · exact ⟨by linarith [(abs_le.mp h).2], by linarith [(abs_le.mp h).1]⟩
    · linarith [hy.1.1]
    · linarith [hy.1.2]
  refine (measureReal_mono sub isCompact_Icc.measure_lt_top.ne).trans ?_
  rw [Real.volume_real_Icc_of_le (by linarith : x-d ≤ x+d)]
  linarith

#print axioms coneArc_volume
end ADM.Slice
