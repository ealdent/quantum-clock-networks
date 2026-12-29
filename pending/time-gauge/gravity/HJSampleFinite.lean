import HJSampleLaw

/-!
# Limits of finite observations

The full sequence may distinguish two laws with probability one even though
no estimator using any fixed finite subset of coordinates can do so.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace ADM.Quantum.HJ.Sample

private theorem pi_ac (μ ν : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (s : Finset ℕ) (h : ∀ i ∈ s, μ i ≪ ν i) :
    (Measure.pi fun i : s => μ i) ≪ (Measure.pi fun i : s => ν i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Measure.pi_of_empty _, Measure.pi_of_empty _]
  | @insert n s hn ih =>
    have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hu : (Measure.pi fun i : ↥({n} : Finset ℕ) => μ i) ≪
        (Measure.pi fun i : ↥({n} : Finset ℕ) => ν i) := by
      rw [← (measurePreserving_piUnique (fun i : ↥({n} : Finset ℕ) => μ i)).symm.map_eq,
        ← (measurePreserving_piUnique (fun i : ↥({n} : Finset ℕ) => ν i)).symm.map_eq]
      exact (h n (Finset.mem_insert_self _ _)).map (MeasurableEquiv.measurable _)
    have hd : Disjoint ({n} : Finset ℕ) s := Finset.disjoint_singleton_left.mpr hn
    rw [← Finset.singleton_union, ← (measurePreserving_piFinsetUnion hd μ).map_eq,
      ← (measurePreserving_piFinsetUnion hd ν).map_eq]
    exact (hu.prod hs).map (MeasurableEquiv.measurable _)

variable {σ τ : ℕ → ℝ}

/-- The observed marginal on any finite set of mode numbers. -/
def marginal (σ : ℕ → ℝ) (s : Finset ℕ) : Measure (↥s → ℝ) :=
  (law σ).map s.restrict

theorem marginal_product (σ : ℕ → ℝ) (s : Finset ℕ) :
    marginal σ s = Measure.pi (fun i : s => gaussianReal 0 ⟨σ i ^ 2, sq_nonneg _⟩) := by
  unfold marginal
  rw [law_product, Measure.infinitePi_map_restrict]

instance marginal_probability (σ : ℕ → ℝ) (s : Finset ℕ) :
    IsProbabilityMeasure (marginal σ s) := by
  rw [marginal_product]
  infer_instance

private lemma variance_ne_zero {c : ℝ} (h : c ≠ 0) :
    (⟨c ^ 2, sq_nonneg _⟩ : NNReal) ≠ 0 := by
  intro he
  exact pow_ne_zero 2 h (congrArg NNReal.toReal he)

/-- Equality of the zero-variance coordinates is enough for absolute continuity
in either direction. Signs and the magnitudes of the positive variances can differ. -/
theorem marginal_ac (s : Finset ℕ) (h : ∀ i ∈ s, σ i = 0 ↔ τ i = 0) :
    marginal σ s ≪ marginal τ s := by
  rw [marginal_product, marginal_product]
  refine pi_ac (fun i => gaussianReal 0 ⟨σ i ^ 2, sq_nonneg _⟩)
    (fun i => gaussianReal 0 ⟨τ i ^ 2, sq_nonneg _⟩) s ?_
  intro i hi
  by_cases hz : σ i = 0
  · simp only [hz, (h i hi).mp hz]
    exact Measure.AbsolutelyContinuous.rfl
  · exact (gaussianReal_absolutelyContinuous 0 (variance_ne_zero hz)).trans
      (gaussianReal_absolutelyContinuous' 0 (variance_ne_zero (mt (h i hi).mpr hz)))

theorem marginal_equivalent (s : Finset ℕ)
    (hσ : ∀ i ∈ s, σ i ≠ 0) (hτ : ∀ i ∈ s, τ i ≠ 0) :
    marginal σ s ≪ marginal τ s ∧ marginal τ s ≪ marginal σ s :=
  ⟨marginal_ac s fun i hi => iff_of_false (hσ i hi) (hτ i hi),
    marginal_ac s fun i hi => iff_of_false (hτ i hi) (hσ i hi)⟩

/-- Even an arbitrary function of a finite marginal cannot have different almost sure
values for two models with the same zero-variance pattern on the observed modes. -/
theorem finite_exact (s : Finset ℕ) (h : ∀ i ∈ s, σ i = 0 ↔ τ i = 0)
    {α : Type*} (f : (↥s → ℝ) → α) {L M : α}
    (hσ : ∀ᵐ y ∂marginal σ s, f y = L) (hτ : ∀ᵐ y ∂marginal τ s, f y = M) :
    L = M := by
  obtain ⟨_, h₁, h₂⟩ := (hσ.and (hτ.filter_mono (marginal_ac s h).ae_le)).exists
  exact h₁.symm.trans h₂

/-- Acceptance whenever one of a countable family of finite observations passes.
This includes tests that may request more coordinates before accepting. -/
def detected {I : Type*} (s : I → Finset ℕ) (A : ∀ i, Set (↥(s i) → ℝ)) : Set (ℕ → ℝ) :=
  ⋃ i, (s i).restrict (π := fun _ => ℝ) ⁻¹' A i

/-- A countable union of finite tests cannot accept with positive probability under
one law and zero probability under another sharing its pattern of zero variances. -/
theorem detected_null {I : Type*} [Countable I]
    (s : I → Finset ℕ) (A : ∀ i, Set (↥(s i) → ℝ)) (hA : ∀ i, MeasurableSet (A i))
    (h : ∀ n, σ n = 0 ↔ τ n = 0)
    (hτ : law τ (detected s A) = 0) : law σ (detected s A) = 0 := by
  unfold detected at *
  rw [measure_iUnion_null_iff] at hτ ⊢
  intro i
  have htest : ∀ ρ, marginal ρ (s i) (A i) = law ρ ((s i).restrict ⁻¹' A i) :=
    fun _ => Measure.map_apply (s i).measurable_restrict (hA i)
  rw [← htest]
  exact marginal_ac (s i) (fun n _ => h n) ((htest τ).trans (hτ i))

theorem no_finite_detection {I : Type*} [Countable I]
    (s : I → Finset ℕ) (A : ∀ i, Set (↥(s i) → ℝ)) (hA : ∀ i, MeasurableSet (A i))
    (h : ∀ n, σ n = 0 ↔ τ n = 0) :
    ¬ (law σ (detected s A) = 1 ∧ law τ (detected s A) = 0) := by
  rintro ⟨hσ, hτ⟩
  exact zero_ne_one ((detected_null s A hA h hτ).symm.trans hσ)

#print axioms marginal_product
#print axioms marginal_probability
#print axioms marginal_ac
#print axioms marginal_equivalent
#print axioms finite_exact
#print axioms detected_null
#print axioms no_finite_detection

end ADM.Quantum.HJ.Sample
