import TorusSharpBase

/-! # Match complete families across two Hilbert spaces -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory AntiWick
open scoped Real
variable {f : ℝ → ℝ} {a C : ℝ}

-- Generalize the dense-range construction of GowdyPairGram to different spaces.
variable {X Y J : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace X] [CompleteSpace Y]
  {a : J → X} {b : J → Y}

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem finite_inner (he : ∀ i j, ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ) (x : J →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ a x‖ = ‖Finsupp.linearCombination ℂ b x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,he]

omit [CompleteSpace X] in
private theorem extendBetween {E : Type} [AddCommGroup E] [Module ℂ E]
    (a : E →ₗ[ℂ] X) (b : E →ₗ[ℂ] Y) (C : ℝ) (hd : DenseRange a)
    (hb : ∀ x, ‖b x‖ ≤ C * ‖a x‖) :
    ∃ T : X →L[ℂ] Y, ∀ x, T (a x) = b x := by
  let K := LinearMap.range a
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective
    a.rangeRestrict (LinearMap.range_rangeRestrict a)
  have hr' (x : K) : a (r x) = x := congrArg Subtype.val (LinearMap.congr_fun hr x)
  let S : K →L[ℂ] Y := (b.comp r).mkContinuous C (by
    intro x
    change ‖b (r x)‖ ≤ C * ‖(x : X)‖
    simpa only [hr' x] using hb (r x))
  have hd' : DenseRange K.subtypeL := by
    intro w
    apply closure_mono _ (hd w)
    rintro _ ⟨x,rfl⟩
    exact ⟨a.rangeRestrict x,rfl⟩
  refine ⟨S.extend K.subtypeL hd' K.subtypeₗᵢ.isometry.isUniformInducing, fun x => ?_⟩
  change S.extend _ _ _ (K.subtypeL (a.rangeRestrict x)) = _
  rw [ContinuousLinearMap.extend_eq]
  change b (r (a.rangeRestrict x)) = b x
  have he : a (r (a.rangeRestrict x)) = a x := hr' _
  have h := hb (r (a.rangeRestrict x) - x)
  rw [map_sub a, he, sub_self, norm_zero, mul_zero, norm_le_zero_iff, map_sub] at h
  exact sub_eq_zero.mp h


theorem match_gram
    (ha : Dense ((Submodule.span ℂ (Set.range a)) : Set X))
    (hb : Dense ((Submodule.span ℂ (Set.range b)) : Set Y))
    (he : ∀ i j, ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ) :
    ∃ A : X ≃ₗᵢ[ℂ] Y, ∀ i, A (a i) = b i := by
  rw [← Finsupp.range_linearCombination] at ha hb
  change DenseRange (Finsupp.linearCombination ℂ a) at ha
  change DenseRange (Finsupp.linearCombination ℂ b) at hb
  let A := Finsupp.linearCombination ℂ a
  let B := Finsupp.linearCombination ℂ b
  obtain ⟨T,ht⟩ := extendBetween A B 1 ha (by
    intro x
    rw [one_mul]
    exact (finite_inner he x).ge)
  have hn (x : X) : ‖T x‖ = ‖x‖ := by
    refine ha.induction_on x (isClosed_eq T.continuous.norm continuous_norm) ?_
    intro y
    change ‖T (A y)‖ = ‖A y‖
    rw [ht]
    exact (finite_inner he y).symm
  let V : X →ₗᵢ[ℂ] Y := ⟨T.toLinearMap,hn⟩
  have hv : Function.Surjective V := by
    intro y
    refine hb.induction_on (p := fun z => z ∈ Set.range V) y
      V.isometry.isClosedEmbedding.isClosed_range ?_
    exact fun x => ⟨A x,ht x⟩
  refine ⟨LinearIsometryEquiv.ofSurjective V hv,fun i => ?_⟩
  change T (a i) = b i
  simpa only [A,B,Finsupp.linearCombination_single,one_smul] using ht (Finsupp.single i 1)
#print axioms match_gram

end ADM.Quantum.Sharp
