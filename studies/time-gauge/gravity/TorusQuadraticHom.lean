import TorusQuadraticInvariant

/-! # Isometric star automorphisms for a finite set of wave pairs. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
open TorusUnitary (Limit)
open AntiWick.Infinite (AllOcc)
open AntiWick.Infinite.Occupation (ParticleCap)
variable {a s c : ℝ} {u : Atlas s c}

variable (s c : ℝ) (A : Finset Site) (p q r : ℝ) (P Q : End)

theorem transport_comp :
    transport s c A p q (transport s c A q r P) = transport s c A p r P := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [transport_apply,physicalU_comp]

theorem transport_self : transport s c A p p P = P := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h (y : ↥neutral) : physicalU s c A p p y = y :=
    Subtype.ext (propagate_self s c A p y.val)
  rw [transport_apply,h,h]

theorem transport_inj : Function.Injective (transport s c A p q) := by
  intro P Q he
  have h := congrArg (transport s c A q p) he
  rwa [transport_comp,transport_comp,transport_self,transport_self] at h

theorem transport_add :
    transport s c A p q (P+Q) = transport s c A p q P + transport s c A p q Q := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.add_apply,transport_apply,map_add]

theorem transport_scale (z : ℂ) :
    transport s c A p q (z • P) = z • transport s c A p q P := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.smul_apply,transport_apply,map_smul]

theorem transport_mul :
    transport s c A p q (P*Q) = transport s c A p q P * transport s c A p q Q := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.mul_apply,transport_apply]
  rw [←physicalU_reverse s c A p q,LinearIsometryEquiv.apply_symm_apply]

theorem transport_one : transport s c A p q 1 = 1 := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [transport_apply,ContinuousLinearMap.one_apply,←physicalU_reverse s c A p q,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem transport_star :
    transport s c A p q (star P) = star (transport s c A p q P) := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,transport_apply,transport_apply,
    ←physicalU_reverse s c A p q,← (physicalU s c A p q).inner_map_map y,
    LinearIsometryEquiv.apply_symm_apply,ContinuousLinearMap.adjoint_inner_right,
    LinearIsometryEquiv.inner_map_eq_flip,LinearIsometryEquiv.symm_symm]

theorem transport_norm_le : ‖transport s c A p q P‖ ≤ ‖P‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x => ?_
  rw [transport_apply,LinearIsometryEquiv.norm_map]
  exact (P.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

theorem transport_norm : ‖transport s c A p q P‖ = ‖P‖ := by
  refine le_antisymm (transport_norm_le ..) ?_
  have h := transport_norm_le s c A q p (transport s c A p q P)
  rwa [transport_comp,transport_self] at h
#print axioms transport_comp
#print axioms transport_self
#print axioms transport_inj
#print axioms transport_add
#print axioms transport_scale
#print axioms transport_mul
#print axioms transport_one
#print axioms transport_star
#print axioms transport_norm_le
#print axioms transport_norm

end ADM.Quantum.Osgood.Quadratic
