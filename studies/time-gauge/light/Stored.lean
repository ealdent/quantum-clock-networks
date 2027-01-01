import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Count

/- **A space with one state for each pattern.** A countable set `X` of patterns is given, and a space `W` for the rest. A state of the whole has one state of the rest for each pattern. A step `σ` from pattern to pattern gives an operator `lower σ` that moves the states along it, and its adjoint moves them back. `Light` uses this for a quantum field. Nothing on this page is special to clocks. -/
namespace Stored
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap MeasureTheory

section store
variable {X : Type*} [Countable X] [MeasurableSpace X] [DiscreteMeasurableSpace X] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

variable (X W) in
/-- One state of the rest `W` for each pattern in `X`, with squared lengths that have a finite sum. -/
abbrev Store := Lp W 2 (Measure.count : Measure X)

omit [Countable X] [DiscreteMeasurableSpace X] [InnerProductSpace ℂ W] in
theorem same {f g : Store X W} (h : ∀ x, f x = g x) : f = g := Lp.ext (Filter.Eventually.of_forall h)

omit [Countable X] [DiscreteMeasurableSpace X] [InnerProductSpace ℂ W] in
theorem at_ {f : X → W} (h : MemLp f 2 (Measure.count : Measure X)) (x : X) : h.toLp f x = f x := Measure.ae_count_iff.mp h.coeFn_toLp x

omit [Countable X] [DiscreteMeasurableSpace X] [InnerProductSpace ℂ W] in
theorem at_add (f g : Store X W) (x : X) : (f + g) x = f x + g x := Measure.ae_count_iff.mp (Lp.coeFn_add f g) x

omit [Countable X] [DiscreteMeasurableSpace X] in
theorem at_smul (c : ℂ) (f : Store X W) (x : X) : (c • f) x = c • f x := Measure.ae_count_iff.mp (Lp.coeFn_smul c f) x

theorem fewer {σ : X → X} (hσ : Function.Injective σ) : Measure.map σ (Measure.count : Measure X) = Measure.count.restrict (Set.range σ) := by
  ext s hs
  rw [Measure.map_apply (measurable_of_countable σ) hs, Measure.restrict_apply hs, ← Set.image_preimage_eq_inter_range, Measure.count_injective_image hσ]

omit [InnerProductSpace ℂ W] in
theorem taken {σ : X → X} (hσ : Function.Injective σ) (f : X → W) : eLpNorm (fun x => f (σ x)) 2 (Measure.count : Measure X) = eLpNorm f 2 (Measure.count.restrict (Set.range σ)) := by
  rw [← fewer hσ]
  exact (eLpNorm_map_measure StronglyMeasurable.of_discrete.aestronglyMeasurable (measurable_of_countable σ).aemeasurable).symm

omit [InnerProductSpace ℂ W] in
theorem taken_mem {σ : X → X} (hσ : Function.Injective σ) (f : Store X W) : MemLp (fun x => f (σ x)) 2 (Measure.count : Measure X) := by
  refine ⟨StronglyMeasurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [taken hσ]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt (Lp.memLp f).2

/-- What is found at the pattern `σ x` is put at the pattern `x`. What is found elsewhere is lost. -/
noncomputable def lower (σ : X → X) (hσ : Function.Injective σ) : Store X W →L[ℂ] Store X W :=
  LinearMap.mkContinuous
    { toFun := fun f => (taken_mem hσ f).toLp _
      map_add' := fun f g => same fun x => by rw [at_, at_add, at_add, at_, at_]
      map_smul' := fun c f => same fun x => by rw [at_, at_smul, RingHom.id_apply, at_smul, at_] } 1 fun f => by
    rw [one_mul]
    show ‖(taken_mem hσ f).toLp _‖ ≤ ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, taken hσ]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ Measure.restrict_le_self)

variable {σ τ : X → X} (hσ : Function.Injective σ) (hτ : Function.Injective τ)

theorem lower_at (f : Store X W) (x : X) : lower σ hσ f x = f (σ x) := at_ (taken_mem hσ f) x

theorem lower_small : ‖lower (W := W) σ hσ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem lower_com (com : ∀ x, σ (τ x) = τ (σ x)) : lower (W := W) σ hσ * lower τ hτ = lower τ hτ * lower σ hσ := by
  refine ContinuousLinearMap.ext fun f => same fun x => ?_
  simp only [ContinuousLinearMap.mul_apply, lower_at, com]

variable [CompleteSpace W]

/-- The state that is `w` at the pattern `x` and nothing elsewhere. -/
noncomputable def only (x : X) (w : W) : Store X W := indicatorConstLp 2 (measurableSet_singleton x) (by simp) w

omit [Countable X] in
theorem only_inner (x : X) (w : W) (f : Store X W) : ⟪only x w, f⟫_ℂ = ⟪w, f x⟫_ℂ := by
  rw [only, L2.inner_indicatorConstLp_eq_inner_setIntegral, Measure.restrict_singleton]
  simp

omit [Countable X] [InnerProductSpace ℂ W] [CompleteSpace W] in
theorem only_at (x : X) (w : W) (y : X) [Decidable (y = x)] : only x w y = if y = x then w else 0 := by
  have := Measure.ae_count_iff.mp (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_singleton x) (hμs := by simp) (c := w) (μ := (Measure.count : Measure X))) y
  rw [only, this, Set.indicator_apply]
  simp

omit [CompleteSpace W] in
theorem lower_only (x : X) (w : W) : lower σ hσ (only (σ x) w) = only x w := by
  classical
  refine same fun y => ?_
  rw [lower_at, only_at, only_at]
  simp [hσ.eq_iff]

omit [CompleteSpace W] in
theorem lower_none {y : X} (hy : ∀ x, σ x ≠ y) (w : W) : lower σ hσ (only y w) = 0 := by
  classical
  refine same fun x => ?_
  rw [lower_at, only_at, if_neg (hy x)]
  exact (Measure.ae_count_iff.mp (Lp.coeFn_zero W 2 (Measure.count : Measure X)) x).symm

/-- The way back: what was at `x` is put at `σ x`. -/
theorem raise_at (f : Store X W) (x : X) : adjoint (lower σ hσ) f (σ x) = f x := by
  refine ext_inner_left ℂ fun w => ?_
  rw [← only_inner, adjoint_inner_right, lower_only, only_inner]

/-- A pattern that is no `σ x` gets nothing. -/
theorem raise_none (f : Store X W) {y : X} (hy : ∀ x, σ x ≠ y) : adjoint (lower σ hσ) f y = 0 := by
  refine ext_inner_left ℂ fun w => ?_
  rw [← only_inner, adjoint_inner_right, lower_none hσ hy, inner_zero_left, inner_zero_right]

theorem lower_full : lower (W := W) σ hσ * adjoint (lower σ hσ) = 1 := by
  refine ContinuousLinearMap.ext fun f => same fun x => ?_
  rw [ContinuousLinearMap.mul_apply, lower_at, raise_at]
  rfl

theorem lower_free (com : ∀ x, σ (τ x) = τ (σ x)) (own : ∀ x y, σ x = τ y → ∃ z, y = σ z) : adjoint (lower (W := W) σ hσ) * lower (W := W) τ hτ = lower (W := W) τ hτ * adjoint (lower (W := W) σ hσ) := by
  refine ContinuousLinearMap.ext fun f => same fun y => ?_
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, lower_at]
  by_cases h : ∃ x, σ x = y
  · obtain ⟨x, rfl⟩ := h
    rw [raise_at, lower_at, ← com, raise_at]
  · push_neg at h
    rw [raise_none _ _ h, raise_none]
    intro x hx
    obtain ⟨z, hz⟩ := own x y hx
    exact h z hz.symm


/-- Setting back loses nothing. -/
theorem raise_norm (f : Store X W) : ‖adjoint (lower σ hσ) f‖ = ‖f‖ := by
  have e : ⟪adjoint (lower σ hσ) f, adjoint (lower σ hσ) f⟫_ℂ = ⟪f, f⟫_ℂ := by
    rw [adjoint_inner_left, ← ContinuousLinearMap.mul_apply, lower_full, ContinuousLinearMap.one_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  have e' : ‖adjoint (lower σ hσ) f‖ ^ 2 = ‖f‖ ^ 2 := by exact_mod_cast e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e'

/-- The chance that the pattern is one of those in `s`. -/
noncomputable def chance (s : Set X) (f : Store X W) : ℝ := ∫ x in s, ‖f x‖ ^ 2 ∂Measure.count

omit [Countable X] [DiscreteMeasurableSpace X] [CompleteSpace W] in
theorem chance_all (f : Store X W) : chance Set.univ f = ‖f‖ ^ 2 := by
  have e : ⟪f, f⟫_ℂ = ((∫ x, ‖f x‖ ^ 2 ∂Measure.count : ℝ) : ℂ) := by
    rw [L2.inner_def]
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := fun x => ‖f x‖ ^ 2))
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [inner_self_eq_norm_sq_to_K] at e
  rw [chance, Measure.restrict_univ]
  have e' : ((‖f‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖f x‖ ^ 2 ∂Measure.count : ℝ) : ℂ) := by rw [← e]; norm_cast
  exact (Complex.ofReal_inj.mp e').symm

omit [CompleteSpace W] in
/-- What is found after the step `σ` is what was at the patterns `σ x` before. -/
theorem lower_norm (f : Store X W) : ‖lower σ hσ f‖ ^ 2 = chance (Set.range σ) f := by
  rw [← chance_all, chance, chance, Measure.restrict_univ, ← fewer hσ, integral_map (measurable_of_countable σ).aemeasurable (StronglyMeasurable.of_discrete.aestronglyMeasurable)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [lower_at])

omit [Countable X] [CompleteSpace W] in
theorem chance_not (s : Set X) (f : Store X W) : chance s f + chance sᶜ f = ‖f‖ ^ 2 := by
  have i : Integrable (fun x => ‖f x‖ ^ 2) (Measure.count : Measure X) := (Lp.memLp f).norm.integrable_sq
  rw [← chance_all, chance, chance, chance, Measure.restrict_univ]
  exact integral_add_compl (MeasurableSet.of_discrete) i

/-- A number of length one for each pattern, and one law for the rest. -/
noncomputable def swing (p : X → ℂ) (hp : ∀ x, ‖p x‖ = 1) (R : W ≃ₗᵢ[ℂ] W) : Store X W ≃ₗᵢ[ℂ] Store X W :=
  have mem : ∀ (q : X → ℂ) (_ : ∀ x, ‖q x‖ = 1) (Q : W ≃ₗᵢ[ℂ] W) (f : Store X W), MemLp (fun x => q x • Q (f x)) 2 (Measure.count : Measure X) := fun q hq Q f =>
    (Lp.memLp f).congr_norm StronglyMeasurable.of_discrete.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by rw [norm_smul, hq, one_mul, Q.norm_map])
  have hc : ∀ x, ‖conj (p x)‖ = 1 := fun x => by rw [RCLike.norm_conj, hp]
  { toFun := fun f => (mem p hp R f).toLp _
    invFun := fun f => (mem _ hc R.symm f).toLp _
    map_add' := fun f g => same fun x => by rw [at_, at_add, at_add, at_, at_, map_add, smul_add]
    map_smul' := fun c f => same fun x => by rw [at_, at_smul, RingHom.id_apply, at_smul, at_, map_smul, smul_comm]
    left_inv := fun f => same fun x => by
      rw [at_, at_, map_smul, R.symm_apply_apply, smul_smul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]
      simp
    right_inv := fun f => same fun x => by
      rw [at_, at_, map_smul, R.apply_symm_apply, smul_smul, Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]
      simp
    norm_map' := fun f => by
      show ‖(mem p hp R f).toLp _‖ = ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      refine congrArg _ (eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun x => ?_))
      rw [norm_smul, hp, one_mul, R.norm_map] }

omit [CompleteSpace W] in
theorem swing_at (p : X → ℂ) (hp : ∀ x, ‖p x‖ = 1) (R : W ≃ₗᵢ[ℂ] W) (f : Store X W) (x : X) : swing p hp R f x = p x • R (f x) :=
  at_ (((Lp.memLp f).congr_norm StronglyMeasurable.of_discrete.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by rw [norm_smul, hp, one_mul, R.norm_map])) : MemLp (fun x => p x • R (f x)) 2 (Measure.count : Measure X)) x

end store

#print axioms same
#print axioms at_
#print axioms at_add
#print axioms at_smul
#print axioms fewer
#print axioms taken
#print axioms taken_mem
#print axioms lower_at
#print axioms lower_small
#print axioms lower_com
#print axioms only_inner
#print axioms only_at
#print axioms lower_only
#print axioms lower_none
#print axioms raise_at
#print axioms raise_none
#print axioms lower_full
#print axioms lower_free
#print axioms raise_norm
#print axioms chance_all
#print axioms lower_norm
#print axioms chance_not
#print axioms swing_at
end Stored
