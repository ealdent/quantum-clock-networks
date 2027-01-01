import SplitRelabelBase

/-! # The relabeling representation is faithful and intertwines translations -/
noncomputable section
namespace ADM.Split.Finite.GNS
open TorusSpace Filter Finset UniformSpace
open Moment (variance)
open scoped InnerProductSpace ComplexConjugate Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A


variable (A : R ≃+ R) (hA : ∀ f, variance (A f) = variance f)

theorem relabel_zero (x : Space) : relabel A hA (η 0 x) = η 0 x := by
  rw [relabel_η,map_zero]

theorem relabel_T (f : R) (z : K) :
    relabel A hA (T f z) = T (A f) (relabel A hA z) := by
  have he : (T f).trans (relabel A hA) = (relabel A hA).trans (T (A f)) := by
    refine unitary_ext fun g x => ?_
    rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,T_η,
      relabel_η,relabel_η,T_η,map_add]
  exact congrArg (fun e : K ≃ₗᵢ[ℂ] K => e z) he

theorem relabel_conjugate (f : R) (z : K) :
    relabel A hA (T f ((relabel A hA).symm z)) = T (A f) z := by
  rw [relabel_T,LinearIsometryEquiv.apply_symm_apply]

theorem relabel_refl :
    relabel (AddEquiv.refl R) (fun _ => rfl) = LinearIsometryEquiv.refl ℂ K := by
  apply unitary_ext
  intro f x
  rw [relabel_η]
  rfl

theorem relabel_symm :
    (relabel A hA).symm = relabel A.symm (relabel_inverse_variance A hA) := by
  apply LinearIsometryEquiv.ext
  intro z
  rfl

theorem relabel_trans (B : R ≃+ R) (hB : ∀ f, variance (B f) = variance f) :
    relabel (A.trans B) (relabel_trans_variance A B hA hB) =
      (relabel A hA).trans (relabel B hB) := by
  apply unitary_ext
  intro f x
  rw [relabel_η,LinearIsometryEquiv.trans_apply,relabel_η,relabel_η,AddEquiv.trans_apply]

/-- Affine composition, with each relabeling followed by the indicated translation. -/
theorem relabel_product (B : R ≃+ R) (hB : ∀ f, variance (B f) = variance f)
    (f g : R) (z : K) :
    T f (relabel A hA (T g (relabel B hB z))) =
      T (f + A g) (relabel (B.trans A) (relabel_trans_variance B A hB hA) z) := by
  rw [relabel_T,relabel_trans,LinearIsometryEquiv.trans_apply,T_add]

theorem relabel_unique (U : K ≃ₗᵢ[ℂ] K) (h₀ : ∀ x, U (η 0 x) = η 0 x)
    (hT : ∀ f z, U (T f z) = T (A f) (U z)) : U = relabel A hA := by
  apply unitary_ext
  intro f x
  have he := hT f (η 0 x)
  rw [T_η,add_zero,h₀,T_η,add_zero] at he
  rw [relabel_η,he]

theorem relabel_faithful (B : R ≃+ R) (hB : ∀ f, variance (B f) = variance f)
    (h : relabel A hA = relabel B hB) : A = B := by
  apply AddEquiv.ext
  intro f
  apply T_injective
  apply LinearIsometryEquiv.ext
  intro z
  rw [←relabel_conjugate A hA f z,h,relabel_conjugate]

#print axioms relabel_zero
#print axioms relabel_T
#print axioms relabel_conjugate
#print axioms relabel_refl
#print axioms relabel_symm
#print axioms relabel_trans
#print axioms relabel_product
#print axioms relabel_unique
#print axioms relabel_faithful
end ADM.Split.Finite.GNS
