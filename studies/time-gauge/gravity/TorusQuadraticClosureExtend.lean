import TorusQuadraticClosureBase

/-! # Extending isometric actions on a dense star subalgebra -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set Topology
open scoped InnerProductSpace ComplexConjugate
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (End)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

namespace Closure

variable {A : Type*} [MetricSpace A] [Semiring A] [StarRing A] [Algebra ℂ A]
  [StarModule ℂ A] [IsTopologicalSemiring A] [ContinuousStar A] {S : StarSubalgebra ℂ A}


theorem dense_inc (S : StarSubalgebra ℂ A) : IsDenseInducing (inc S) :=
  ⟨(inc_isometry S).isUniformInducing.isInducing,inc_dense S⟩

def lift (f : S ≃⋆ₐ[ℂ] S) : S.topologicalClosure → S.topologicalClosure :=
  (dense_inc S).extend ((inc S) ∘ f)

theorem lift_inc (f : S ≃⋆ₐ[ℂ] S) (h : Isometry f) (x : S) :
    lift f (inc S x) = inc S (f x) :=
  (dense_inc S).extend_eq ((inc_isometry S).comp h).continuous x

variable [CompleteSpace A]

theorem lift_continuous (f : S ≃⋆ₐ[ℂ] S) (h : Isometry f) : Continuous (lift f) :=
  ((dense_inc S).isUniformInducing_extend (inc_isometry S).isUniformInducing
    ((inc_isometry S).comp h).isUniformInducing).isInducing.continuous

theorem lift_isometry (f : S ≃⋆ₐ[ℂ] S) (h : Isometry f) : Isometry (lift f) := by
  have hc := lift_continuous f h
  apply Isometry.of_dist_eq
  apply (inc_dense S).induction_on₂ (p:=fun x y => dist (lift f x) (lift f y) = dist x y)
  · exact isClosed_eq ((hc.comp continuous_fst).dist (hc.comp continuous_snd))
      (continuous_fst.dist continuous_snd)
  intro x y
  rw [lift_inc f h,lift_inc f h,(inc_isometry S).dist_eq,(inc_isometry S).dist_eq,h.dist_eq]

theorem lift_left (f : S ≃⋆ₐ[ℂ] S) (h : Isometry f) (g : S ≃⋆ₐ[ℂ] S)
    (k : Isometry g) (hi : ∀ x, g (f x) = x) (x : S.topologicalClosure) :
    lift g (lift f x) = x := by
  refine (inc_dense S).induction_on (p:=fun z => lift g (lift f z) = z) x
    (isClosed_eq ((lift_continuous g k).comp (lift_continuous f h)) continuous_id) ?_
  intro z
  rw [lift_inc f h,lift_inc g k,hi]

theorem lift_add (f : S ≃⋆ₐ[ℂ] S) (h : Isometry f) (x y : S.topologicalClosure) :
    lift f (x + y) = lift f x + lift f y := by
  have hc := lift_continuous f h
  refine (inc_dense S).induction_on₂ (p:=fun x y => lift f (x + y) = lift f x + lift f y)
    (isClosed_eq (hc.comp (continuous_fst.add continuous_snd))
      ((hc.comp continuous_fst).add (hc.comp continuous_snd))) ?_ x y
  intro v w
  rw [← map_add,lift_inc f h,lift_inc f h,lift_inc f h,map_add,map_add]

theorem lift_mul (f : S ≃⋆ₐ[ℂ] S) (h : Isometry f) (x y : S.topologicalClosure) :
    lift f (x * y) = lift f x * lift f y := by
  have hc := lift_continuous f h
  refine (inc_dense S).induction_on₂ (p:=fun x y => lift f (x * y) = lift f x * lift f y)
    (isClosed_eq (hc.comp (continuous_fst.mul continuous_snd))
      ((hc.comp continuous_fst).mul (hc.comp continuous_snd))) ?_ x y
  intro v w
  rw [← map_mul,lift_inc f h,lift_inc f h,lift_inc f h,map_mul,map_mul]

theorem lift_star (f : S ≃⋆ₐ[ℂ] S) (h : Isometry f) (x : S.topologicalClosure) :
    lift f (star x) = star (lift f x) := by
  have hs : Continuous (star : S.topologicalClosure → S.topologicalClosure) :=
    (continuous_star.comp continuous_subtype_val).subtype_mk (fun p => star_mem p.property)
  have hc := lift_continuous f h
  refine (inc_dense S).induction_on (p:=fun z => lift f (star z) = star (lift f z))
    x (isClosed_eq (hc.comp hs) (hs.comp hc)) ?_
  intro z
  rw [← map_star,lift_inc f h,lift_inc f h,map_star,map_star]

variable [ContinuousConstSMul ℂ A]

theorem lift_smul (f : S ≃⋆ₐ[ℂ] S) (h : Isometry f) (r : ℂ) (x : S.topologicalClosure) :
    lift f (r • x) = r • lift f x := by
  have hs : Continuous (fun y : S.topologicalClosure => r • y) :=
    (continuous_subtype_val.const_smul r).subtype_mk (fun p => S.topologicalClosure.smul_mem p.property r)
  have hc := lift_continuous f h
  refine (inc_dense S).induction_on (p:=fun z => lift f (r • z) = r • lift f z)
    x (isClosed_eq (hc.comp hs) (hs.comp hc)) ?_
  intro z
  rw [← map_smul,lift_inc f h,lift_inc f h,map_smul,map_smul]

omit [IsTopologicalSemiring A] [ContinuousStar A] [CompleteSpace A] [ContinuousConstSMul ℂ A] in
theorem iso_inverse (f : S ≃⋆ₐ[ℂ] S) (h : Isometry f) : Isometry f.symm := by
  intro x y
  rw [← h.edist_eq, f.apply_symm_apply,f.apply_symm_apply]

/-- Extend a distance-preserving star automorphism and its inverse through
the same dense inclusion. -/
def extend (f : S ≃⋆ₐ[ℂ] S) (h : Isometry f) : S.topologicalClosure ≃⋆ₐ[ℂ] S.topologicalClosure where
  toFun := lift f
  invFun := lift f.symm
  left_inv := lift_left f h f.symm (iso_inverse f h) f.symm_apply_apply
  right_inv := lift_left f.symm (iso_inverse f h) f h f.apply_symm_apply
  map_add' := lift_add f h
  map_mul' := lift_mul f h
  map_star' := lift_star f h
  map_smul' := lift_smul f h

theorem extend_inc (f : S ≃⋆ₐ[ℂ] S) (h : Isometry f) (x : S) :
    extend f h (inc S x) = inc S (f x) := lift_inc f h x

theorem extend_isometry (f : S ≃⋆ₐ[ℂ] S) (h : Isometry f) :
    Isometry (extend f h) := lift_isometry f h

theorem unique (f : S ≃⋆ₐ[ℂ] S) (h : Isometry f)
    {g : S.topologicalClosure → S.topologicalClosure} (hg : Continuous g)
    (he : ∀ x, g (inc S x) = inc S (f x)) (x : S.topologicalClosure) :
    g x = extend f h x := by
  refine (inc_dense S).induction_on (p:=fun x => g x = extend f h x) x
    (isClosed_eq hg (extend_isometry f h).continuous) ?_
  intro y
  rw [he,extend_inc]

theorem comp (f g k : S ≃⋆ₐ[ℂ] S) (hf : Isometry f) (hg : Isometry g)
    (hk : Isometry k) (he : ∀ x, f (g x) = k x) (x : S.topologicalClosure) :
    extend f hf (extend g hg x) = extend k hk x := by
  refine unique k hk (g:=fun x => extend f hf (extend g hg x))
    ((extend_isometry f hf).continuous.comp (extend_isometry g hg).continuous) ?_ x
  intro y
  dsimp only
  rw [extend_inc,extend_inc,he]

#print axioms unique
#print axioms comp
#print axioms extend_isometry
#print axioms extend_inc
end Closure
end ADM.Quantum.Osgood.Quadratic
