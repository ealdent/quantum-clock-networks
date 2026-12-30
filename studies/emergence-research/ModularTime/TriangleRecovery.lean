import ModularTime.SliceMotion

namespace ModularTime.Slices
open Real Returns Finset
open scoped ComplexConjugate
noncomputable section
open MeasureTheory Orientation
variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Λ → ℝ} {h k a d : ℝ} {N : ℕ}

/-- Exactly N distinct unordered tests when N is positive. Only the
reference law needs a lower bound on amplitudes or prior information
on the first step. The rival is an arbitrary probability law. -/
theorem recovery (hx : Measurable X) (hy : Measurable Y) (n : 0 < N)
    (ha : 0 < a) (lo : 0 ≤ d) (hi : d ≤ 1/4)
    (strong : ∀ i j, sampled N i j → 2*a ≤ ‖tri (rows μ X h) i j‖)
    (mesh : 2-2*‖rows μ X h 1‖ + 8*d ≤ (a/16)^2)
    (tests : ∀ i j, sampled N i j →
      ‖tri (rows μ X h) i j - tri (rows ν Y k) i j‖ ≤ a*d) :
    ∃ c : ℝ, ∀ i, i ≤ N →
      ‖rows μ X h i - phase (i*c) * rows ν Y k i‖ ≤ (4+3*π)*d := by
  have data : Fits N (rows μ X h) (rows ν Y k) a d := by
    refine ⟨ha,lo,by simp [rows,spec_zero],by simp [rows,spec_zero],
      fun _ => spec_norm _ _ _, fun _ => spec_norm _ _ _,
      fun i j t => by linarith [strong i j t],?_,tests⟩
    intro i j t
    have e := (abs_norm_sub_norm_le _ _).trans (tests i j t)
    linarith [(abs_le.mp e).2,mul_le_mul_of_nonneg_left hi ha.le,strong i j t]
  apply solve data n hi
  · exact small_step hx ha (by linarith) (ample_input data.top data.ample)
  have e := size_error data 1 n
  exact small_step hy ha (by linarith [(abs_le.mp e).2]) (ample_input data.upper data.ample')

/-- The alternative direction can use any generator, rate and pure
reference spectrum. Taking k negative requires no additional lemma. -/
theorem same_grid (hx : Measurable X) (hy : Measurable Y) (n : 0 < N)
    (ha : 0 < a)
    (strong : ∀ i j, sampled N i j → 2*a ≤ ‖tri (rows μ X h) i j‖)
    (mesh : 2-2*‖rows μ X h 1‖ ≤ (a/16)^2)
    (tests : ∀ i j, sampled N i j → tri (rows μ X h) i j = tri (rows ν Y k) i j) :
    ∃ c : ℝ, ∀ i, i ≤ N → rows μ X h i = phase (i*c) * rows ν Y k i := by
  obtain ⟨c,e⟩ := recovery (μ := μ) (ν := ν) (k := k) hx hy n ha le_rfl (by norm_num)
    strong (by simpa using mesh) (fun i j t => by simp [tests i j t])
  exact ⟨c,fun i r => by simpa [sub_eq_zero] using e i r⟩
end
end ModularTime.Slices
