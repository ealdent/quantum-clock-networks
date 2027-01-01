import SliceGenerator

/-! # A fixed bounded map on the fibers preserves the full common test domain -/
noncomputable section
namespace ADM.Slice.Sample
open Filter Set
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : Frame} {S : Finset X} {U : Surface → Surface}

theorem post_test (L : E →L[ℂ] F) {Ψ : Surface → E} (hΨ : Test f S Ψ) :
    Test f S (fun A => L (Ψ A)) where
  smooth hy hg :=
    (L.restrictScalars ℝ).contDiff.contDiffAt.comp _ (hΨ.smooth hy hg)
  first hy hz he hg hv := by
    have hk := hg
    rw [he] at hk
    exact ((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hΨ.along hy hg).hasDerivAt).deriv.trans
      ((congrArg L (hΨ.first hy hz he hg hv)).trans
        (((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
          (hΨ.along hz hk).hasDerivAt).deriv.symm))

/-- Postcomposition in the value space, with the plot test proved for the result. -/
def post (f : Frame) (S : Finset X) (L : E →L[ℂ] F) :
    ↥(domain f S E) →ₗ[ℂ] ↥(domain f S F) where
  toFun Ψ := ⟨fun A => L (Ψ.val A),post_test L Ψ.property⟩
  map_add' Ψ Φ := Subtype.ext (funext fun A => L.map_add (Ψ.val A) (Φ.val A))
  map_smul' c Ψ := Subtype.ext (funext fun A => L.map_smul c (Ψ.val A))

@[simp] theorem post_apply (f : Frame) (S : Finset X) (L : E →L[ℂ] F)
    (Ψ : ↥(domain f S E)) (A : Surface) :
    (post f S L Ψ).val A = L (Ψ.val A) := rfl

theorem post_comp (f : Frame) (S : Finset X) (M : F →L[ℂ] G) (L : E →L[ℂ] F) :
    post f S (M.comp L) = (post f S M).comp (post f S L) := rfl

@[simp] theorem post_id (f : Frame) (S : Finset X) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] :
    post f S (ContinuousLinearMap.id ℂ E) = LinearMap.id := rfl

@[simp] theorem post_one (f : Frame) (S : Finset X) :
    post f S (1 : E →L[ℂ] E) = 1 := rfl

theorem post_derivative (L : E →L[ℂ] F) (hu : Direction f S U) (Ψ : ↥(domain f S E)) :
    post f S L (derivative E hu Ψ) = derivative F hu (post f S L Ψ) := by
  refine Subtype.ext (funext fun A => ?_)
  change L (delta f S U Ψ.val A) = delta f S U (fun B => L (Ψ.val B)) A
  by_cases hg : Good f S A
  · rw [delta_at hg,delta_at hg]
    exact ((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (Test.lineHas Ψ.property hg (hu.regular hg))).deriv.symm
  rw [delta_off hg,delta_off hg,map_zero]

theorem post_generator (L : E →L[ℂ] F) (h : ℝ) (hu : Direction f S U)
    (Ψ : ↥(domain f S E)) :
    post f S L (generator E h hu Ψ) = generator F h hu (post f S L Ψ) := by
  simp only [generator,LinearMap.smul_apply,map_smul,post_derivative]

#print axioms post_test
#print axioms post
#print axioms post_comp
#print axioms post_id
#print axioms post_derivative
#print axioms post_generator
end ADM.Slice.Sample
