import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup

/- Two rectangular matrices with the same products `A * Aᴴ` differ by a
   unitary on the right. This is the step that the singular value
   decomposition usually supplies. It is proved from the extension of an
   isometry on a subspace to the whole space. -/
namespace Gram
open Matrix
open scoped InnerProductSpace

/-- Two linear maps that give every vector the same length differ by an
    isometry of the target. -/
theorem isometry {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (f g : E →ₗ[ℂ] F) (h : ∀ x, ‖f x‖ = ‖g x‖) : ∃ W : F →ₗᵢ[ℂ] F, ∀ x, W (g x) = f x := by
  obtain ⟨s, hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  have key : ∀ y : LinearMap.range g, g (s y) = y := fun y => by
    have e := congrArg
      (fun φ : LinearMap.range g →ₗ[ℂ] LinearMap.range g => ((φ y : LinearMap.range g) : F)) hs
    simpa using e
  let L : LinearMap.range g →ₗᵢ[ℂ] F :=
    ⟨f ∘ₗ s, fun y => by rw [LinearMap.comp_apply, h, key]; rfl⟩
  refine ⟨L.extend, fun x => ?_⟩
  have e := L.extend_apply ⟨g x, LinearMap.mem_range_self g x⟩
  have z : ‖f (s ⟨g x, LinearMap.mem_range_self g x⟩ - x)‖ = 0 := by
    rw [h, map_sub, key, sub_self, norm_zero]
  rw [norm_eq_zero, map_sub, sub_eq_zero] at z
  exact e.trans z

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The squared length of `Aᴴ x` is read from `A * Aᴴ`. -/
theorem inner_gram (A : Matrix m n ℂ) (x : EuclideanSpace ℂ m) :
    ⟪toEuclideanLin Aᴴ x, toEuclideanLin Aᴴ x⟫_ℂ = ⟪x, toEuclideanLin (A * Aᴴ) x⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_conjTranspose]
  simp [toEuclideanLin_apply, mulVec_mulVec]

/-- **Equal products, one unitary.** If `A * Aᴴ = B * Bᴴ` then `A = B * V`
    for a unitary `V`. -/
theorem right (A B : Matrix m n ℂ) (h : A * Aᴴ = B * Bᴴ) :
    ∃ V ∈ unitaryGroup n ℂ, A = B * V := by
  have norms : ∀ x : EuclideanSpace ℂ m, ‖toEuclideanLin Aᴴ x‖ = ‖toEuclideanLin Bᴴ x‖ := by
    intro x
    have e := inner_gram A x
    rw [h, ← inner_gram B x, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast e)
  obtain ⟨W, hW⟩ := isometry (toEuclideanLin Aᴴ) (toEuclideanLin Bᴴ) norms
  let Wm : Matrix n n ℂ := (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm W.toContinuousLinearMap
  have back : toEuclideanCLM (n := n) (𝕜 := ℂ) Wm = W.toContinuousLinearMap :=
    (toEuclideanCLM (n := n) (𝕜 := ℂ)).apply_symm_apply _
  have unit : star Wm * Wm = 1 := by
    have e : toEuclideanCLM (n := n) (𝕜 := ℂ) (star Wm * Wm)
        = toEuclideanCLM (n := n) (𝕜 := ℂ) 1 := by
      rw [map_mul, map_star, map_one, back, ContinuousLinearMap.star_eq_adjoint]
      exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp W.norm_map
    exact (toEuclideanCLM (n := n) (𝕜 := ℂ)).injective e
  have prod : Wm * Bᴴ = Aᴴ := by
    apply toEuclideanLin.injective
    ext x : 1
    have e : toEuclideanCLM (n := n) (𝕜 := ℂ) Wm (toEuclideanLin Bᴴ x) = toEuclideanLin Aᴴ x := by
      rw [back]
      exact hW x
    rw [← e]
    simp [toEuclideanLin_apply, mulVec_mulVec]
  refine ⟨star Wm, unitary.star_mem (mem_unitaryGroup_iff'.mpr unit), ?_⟩
  have e := congrArg conjTranspose prod
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at e
  rw [star_eq_conjTranspose, e]

/-- The same on the other side: if `Aᴴ * A = Bᴴ * B` then `A = U * B` for
    a unitary `U`. -/
theorem left (A B : Matrix m n ℂ) (h : Aᴴ * A = Bᴴ * B) :
    ∃ U ∈ unitaryGroup m ℂ, A = U * B := by
  obtain ⟨V, hV, e⟩ := right Aᴴ Bᴴ (by simpa using h)
  refine ⟨star V, unitary.star_mem hV, ?_⟩
  have e' := congrArg conjTranspose e
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at e'
  rw [star_eq_conjTranspose, e']

/-- **Any unit vector can be carried to any other** by a unitary. -/
theorem transitive (x y : n → ℂ) (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    ∃ U ∈ unitaryGroup n ℂ, U *ᵥ x = y := by
  have hx' : ∑ k, star (x k) * x k = 1 := hx
  have hy' : ∑ k, star (y k) * y k = 1 := hy
  obtain ⟨U, hU, e⟩ := left (replicateCol Unit y) (replicateCol Unit x) (by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, replicateCol_apply]
    exact hy'.trans hx'.symm)
  refine ⟨U, hU, ?_⟩
  ext i
  have := congrFun (congrFun e i) ()
  simpa [Matrix.mul_apply, mulVec, dotProduct] using this.symm

#print axioms isometry
#print axioms inner_gram
#print axioms right
#print axioms left
#print axioms transitive
end Gram
