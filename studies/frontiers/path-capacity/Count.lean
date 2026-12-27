import Frontiers.path_capacity.extensions.Candidate

/-! From the integrated candidate to the exact finite count. -/
namespace PathFlow
open MeasureTheory Set Filter Topology PathContact
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : Measure ℝ} {h : ℝ → E} {b L : ℝ} {x₀ : E}

/-- Extend the free-arc formulas to the force. For a vanishing sine
only scalar consistency is needed. Otherwise symmetry determines the
component in the direction of the first vector. -/
theorem arc (a : Candidate μ h x₀ b L) {t z : ℝ} (next : Next (data μ h x₀ b L) t z) :
    Arc (data μ h x₀ b L) t z := by
  let x := trajectory μ h x₀ b
  let v := outgoing μ h x₀ b
  let c := Real.cos (z-t)
  let s := Real.sin (z-t)
  have ht := range a next.1
  have hz := range a next.2.1
  obtain ⟨f,g⟩ := free (x₀ := x₀) (b := b) a.integrable next.2.2.1 next.2.2.2
  change x z = c • x t + s • v t at f
  have u := Real.cos_sq_add_sin_sq (z-t)
  by_cases e : s = 0
  · refine ⟨c,s,inner ℝ (v t) (h t) • x t,u,f,g,?_,?_⟩
    · rw [e, zero_smul, add_zero] at f
      change h z = _
      rw [e, zero_smul, add_zero]
      exact a.consistent z hz t ht c f
    · change inner ℝ (x t) _ = _
      rw [inner_smul_right, real_inner_self_eq_norm_sq, show ‖x t‖ = 1 from a.unit t ht,
        one_pow,mul_one]
      rfl
  · refine ⟨c,s,s⁻¹ • (h z - c • h t),u,f,g,?_,?_⟩
    · change h z = c • h t + _
      rw [smul_inv_smul₀ e,add_sub_cancel]
    · have q : inner ℝ (x t) (h z) = inner ℝ (x z) (h t) := a.symmetric t ht z hz
      have m : inner ℝ (x t) (h t) = 0 := on_support a t next.1
      change inner ℝ (x t) (s⁻¹ • (h z - c • h t)) = inner ℝ (v t) (h t)
      rw [inner_smul_right, inner_sub_right, inner_smul_right, m, mul_zero, sub_zero, q,
        f, inner_add_left, real_inner_smul_left,real_inner_smul_left,m,mul_zero,zero_add,
        inv_mul_cancel_left₀ e]

theorem moment_integrable [IsFiniteMeasure μ] (a : Candidate μ h x₀ b L) :
    Integrable (fun t => ‖h t‖^2) μ := by
  have hi := (a.regular.norm.pow 2).integrableOn_compact (μ := μ) isCompact_Icc
  unfold IntegrableOn at hi
  rwa [Measure.restrict_eq_self_of_ae_mem a.inside] at hi

variable [CompleteSpace E]

theorem laws (a : Candidate μ h x₀ b L) : Laws (data μ h x₀ b L) where
  length := a.length
  pressure := a.positive
  compact := compact_support a.inside
  first := origin a
  last := endpoint a
  range := range a
  mass _ _ := ENNReal.toReal_nonneg
  maximal := a.maximal
  zero := on_support a
  form := on_support a
  left t ht pos := by
    have tr := range a ht
    have e : Icc 0 L ∈ 𝓝[<] t :=
      mem_of_superset (Ioo_mem_nhdsLT pos) (fun r hr => ⟨hr.1.le,hr.2.le.trans tr.2⟩)
    exact quadratic_deriv notMem_Iio_self (left_deriv a.integrable t)
      ((a.regular t tr).mono_of_mem_nhdsWithin e)
      (Eventually.mono e fun y hy => a.symmetric y hy t tr)
  right t ht lt := by
    have tr := range a ht
    have e : Icc 0 L ∈ 𝓝[>] t :=
      mem_of_superset (Ioo_mem_nhdsGT lt) (fun r hr => ⟨tr.1.trans hr.1.le,hr.2.le⟩)
    exact quadratic_deriv notMem_Ioi_self (right_deriv a.integrable t)
      ((a.regular t tr).mono_of_mem_nhdsWithin e)
      (Eventually.mono e fun y hy => a.symmetric y hy t tr)
  start := at_zero (a.inside.mono fun _ hu => hu.1)
  stop := a.terminal
  in_unit t ht pos := a.in_unit t ⟨pos,(range a ht).2⟩
  out_unit t ht lt := a.out_unit t ⟨(range a ht).1,lt⟩
  jump t _ := jump a.integrable a.positive t
  free _ _ := arc a

theorem finite [IsFiniteMeasure μ] (a : Candidate μ h x₀ b L) : μ.support.Finite :=
  finite_measure_support (laws a) rfl (fun _ => rfl) (moment_integrable a)

/-- The exact number of active signal positions, for any Borel prior
satisfying the integrated hypotheses. No finiteness or a priori gap
assumption on the support occurs on the left. -/
theorem count [IsProbabilityMeasure μ] (a : Candidate μ h x₀ b L) :
    ∃ I : Finset ℝ, (I : Set ℝ) = μ.support ∧
      (∫ t, ‖h t‖^2 ∂μ) = 2*((I.card : ℝ)-1)*b^2 / μ.real {0} ∧
      0 < μ.real {0} ∧ μ.real {L} = μ.real {0} ∧
      (∀ t ∈ I, 0 < μ.real {t}) ∧ (∑ t ∈ I, μ.real {t}) = 1 := by
  obtain ⟨I,all,eq,pos,same,each⟩ := exact_count (laws a) rfl (fun _ => rfl) (moment_integrable a)
  exact ⟨I,all,eq,pos,same,each,norm_prior all⟩

theorem bound [IsFiniteMeasure μ] (a : Candidate μ h x₀ b L) {W : ℝ}
    (var : (∫ t, ‖h t‖^2 ∂μ) ≤ 50) (point : μ.real {0} * W ≤ 1)
    (ratio : 5*L ≤ 8*W) (press : 1 ≤ 31000*b*L) :
    ∃ I : Finset ℝ, (I : Set ℝ) = μ.support ∧ (I.card:ℝ) ≤ 1 + 40000000000*L :=
  ceiling (laws a) (allowance (fun _ => rfl) (moment_integrable a)) var point ratio press

end
end PathFlow
