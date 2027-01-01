import ShearWeakBorn

/-! # An infinitesimal bound for every common POVM, including unsharp probes -/
noncomputable section
namespace ADM.Quantum.Shear.Weak
open MeasureTheory Filter
open scoped Topology InnerProductSpace
attribute [local instance] VolumeLaw.cylinders
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 255000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (M : POVM H) (x y : H)
  {f : Q → ℝ} (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1)

private def step (n : ℕ) : SimpleFunc Q ℝ :=
  SimpleFunc.approxOn f hf Set.univ 0 (Set.mem_univ _) n

private theorem step_limit (z : Q) : Tendsto (fun n => step hf n z) atTop (𝓝 (f z)) :=
  SimpleFunc.tendsto_approxOn hf (Set.mem_univ 0) (subset_closure (Set.mem_univ _))

include hb

private theorem step_bound (n : ℕ) (z : Q) : ‖step hf n z‖ ≤ 2 :=
  (SimpleFunc.norm_approxOn_zero_le hf (Set.mem_univ 0) z n).trans (by linarith [hb z])

private theorem mean_limit :
    Tendsto (fun n => mean M x (step hf n)) atTop (𝓝 (mean M x f)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ))
  · exact fun n => (step hf n).measurable.aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall (step_bound hf hb n)
  · exact Eventually.of_forall (step_limit hf)

private theorem variation_limit :
    Tendsto (fun n => variation M x y (step hf n)) atTop (𝓝 (variation M x y f)) :=
  ((mean_limit M (x+y) hf hb).sub (mean_limit M x hf hb)).sub (mean_limit M y hf hb)

private theorem square_limit :
    Tendsto (fun n => mean M x (fun z => (step hf n z)^2)) atTop
      (𝓝 (mean M x (fun z => (f z)^2))) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ)^2)
  · exact fun n => ((step hf n).measurable.pow_const 2).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    refine Eventually.of_forall fun z => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (step_bound hf hb n z) _
  · exact Eventually.of_forall fun z => (step_limit hf z).pow 2

include hf

theorem mean_expand (s : ℝ) :
    mean M (x + (s:ℂ) • y) f = mean M x f + s*variation M x y f + s^2*mean M y f := by
  refine tendsto_nhds_unique (mean_limit M (x + (s:ℂ) • y) hf hb) ?_
  simp only [simple_expand]
  exact ((mean_limit M x hf hb).add ((variation_limit M x y hf hb).const_mul s)).add
    ((mean_limit M y hf hb).const_mul (s^2))

theorem variation_bound :
    (variation M x y f)^2 ≤ 4 * ‖y‖^2 * mean M x (fun z => (f z)^2) := by
  exact le_of_tendsto_of_tendsto' ((variation_limit M x y hf hb).pow 2)
    ((square_limit M x hf hb).const_mul (4*‖y‖^2)) fun n => simple_bound M x y (step hf n)

theorem line_derivative :
    HasDerivAt (fun s : ℝ => mean M (x + (s:ℂ) • y) f) (variation M x y f) 0 := by
  simp only [mean_expand M x y hf hb]
  convert (((hasDerivAt_id' (0:ℝ)).mul_const (variation M x y f)).const_add
    (mean M x f)).add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (mean M y f)) using 1
  norm_num

/-- A real first moment represented by a symmetric observable automatically
obeys the required probe-vector bound. Symmetry is on the bounded probe. -/
theorem observable_bound (A : H →ₗ[ℂ] H)
    (hs : ∀ v w, ⟪A v,w⟫_ℂ = ⟪v,A w⟫_ℂ)
    (he : ∀ v, mean M v f = (⟪v,A v⟫_ℂ).re) :
    ‖A x‖^2 ≤ mean M x (fun z => (f z)^2) := by
  have hv : variation M x (A x) f = 2*‖A x‖^2 := by
    rw [variation,he,he,he,map_add,inner_add_left,inner_add_right,inner_add_right,
      ← hs x (A x),inner_self_eq_norm_sq_to_K]
    change ((⟪x,A x⟫_ℂ + (‖A x‖:ℂ)^2) +
      ((‖A x‖:ℂ)^2 + ⟪A x,A (A x)⟫_ℂ)).re - _ - _ = _
    rw [← Complex.ofReal_pow,Complex.add_re,Complex.add_re,Complex.add_re,Complex.ofReal_re]
    ring
  have h := variation_bound M x (A x) hf hb
  rw [hv] at h
  by_cases hz : A x = 0
  · rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact integral_nonneg fun _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ (show 0 < 4 * ‖A x‖^2 from mul_pos (by norm_num)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)))
  exact (le_of_eq (by ring : 4 * ‖A x‖^2 * ‖A x‖^2 = (2*‖A x‖^2)^2)).trans h

#print axioms mean_expand
#print axioms variation_bound
#print axioms line_derivative
#print axioms observable_bound
end ADM.Quantum.Shear.Weak
