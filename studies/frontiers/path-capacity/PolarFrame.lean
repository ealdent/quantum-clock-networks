import Frontiers.path_capacity.extensions.PathTickets

/-! Two square amplitudes with identical Gram matrices differ by a
left unitary, even with zero singular values. Use the finite-dimensional
extension of a linear isometry on the range. -/
namespace PathMoments
open Matrix SignalInfo SignalRead
open scoped MatrixOrder ComplexOrder ComplexInnerProductSpace
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E]

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

theorem extend_map (A B : V →ₗ[ℂ] V)
    (h : ∀ x, ‖B x‖ = ‖A x‖) : ∃ U : V →ₗᵢ[ℂ] V, ∀ x, U (A x) = B x := by
  obtain ⟨g,r⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have s (x : LinearMap.range A) : A (g x) = x :=
    congrArg Subtype.val (DFunLike.congr_fun r x)
  let W : LinearMap.range A →ₗᵢ[ℂ] V :=
    { toLinearMap := B.comp g
      norm_map' := fun x => (h (g x)).trans (congrArg norm (s x)) }
  refine ⟨W.extend,fun x => ?_⟩
  have t := W.extend_apply (A.rangeRestrict x)
  change W.extend (A x) = B (g (A.rangeRestrict x)) at t
  rw [t,← sub_eq_zero,← map_sub,← norm_eq_zero,h,map_sub,s]
  change ‖A x - A x‖ = 0
  simp

theorem same_norm (A B : V →ₗ[ℂ] V)
    (m : (LinearMap.adjoint A).comp A = (LinearMap.adjoint B).comp B) (x : V) :
    ‖B x‖ = ‖A x‖ := by
  have u := DFunLike.congr_fun m x
  rw [LinearMap.comp_apply,LinearMap.comp_apply] at u
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [@norm_sq_eq_re_inner ℂ,@norm_sq_eq_re_inner ℂ,
    ← LinearMap.adjoint_inner_right B,← LinearMap.adjoint_inner_right A,u]

end

theorem as_product (A B : CMat E) :
    (A*B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,toEuclideanLin_apply,WithLp.ofLp_toLp,mulVec_mulVec]

theorem as_one :
    (1 : CMat E).toEuclideanLin = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [toEuclideanLin_apply,one_mulVec]
  rfl

theorem frames (A B : CMat E) (h : Aᴴ*A = Bᴴ*B) :
    ∃ U : Frame E, U.val * A = B := by
  have m := congrArg Matrix.toEuclideanLin h
  simp only [as_product,toEuclideanLin_conjTranspose_eq_adjoint] at m
  obtain ⟨U,t⟩ := extend_map _ _ (same_norm _ _ m)
  let C := Matrix.toEuclideanLin.symm U.toLinearMap
  have e : C.toEuclideanLin = U.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have u : Cᴴ * C = 1 := by
    apply Matrix.toEuclideanLin.injective
    rw [as_product,toEuclideanLin_conjTranspose_eq_adjoint,e,as_one]
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [LinearMap.comp_apply,LinearMap.adjoint_inner_right]
    exact U.inner_map_map y x
  refine ⟨⟨C,Matrix.mem_unitaryGroup_iff'.mpr u⟩,?_⟩
  change C * A = B
  apply Matrix.toEuclideanLin.injective
  rw [as_product,e]
  exact LinearMap.ext t

end
end PathMoments
