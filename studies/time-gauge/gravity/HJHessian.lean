import HJSpace

/-! # Hessian of an integrated local functional

Differentiate the already descended momentum against every fixed
test variation. Uniqueness of these scalar derivatives and separation
of the pairing identify the full Hessian independently of the label.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

private def rawHessian (z : Q) (f : Integrated) : Module.End ℝ (Fields J) :=
  region.calculus.hessian z f.property.choose

private theorem raw_second (z : Q) (f : Integrated) (v w : Fields J) :
    HasDerivAt (fun t => region.calculus.pair (momentumAt (region.calculus.vary z v t) f) w)
      (region.calculus.pair (rawHessian z f v) w) 0 := by
  have e : ofLabel f.property.choose = f := Subtype.ext f.property.choose_spec
  have h := region.calculus.dmom z v f.property.choose w
  simp_rw [← momentumAt_label, e] at h
  exact h

/-- The derivative of momentum, taken against fixed test fields. -/
def hessianAt (z : Q) : Integrated →ₗ[ℝ] Module.End ℝ (Fields J) where
  toFun := rawHessian z
  map_add' f g := by
    apply LinearMap.ext
    intro v
    apply region.calculus.separate
    intro w
    have h := raw_second z (f+g) v w
    simp only [map_add, LinearMap.add_apply] at h ⊢
    exact h.unique ((raw_second z f v w).add (raw_second z g v w))
  map_smul' c f := by
    apply LinearMap.ext
    intro v
    apply region.calculus.separate
    intro w
    have h := raw_second z (c • f) v w
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h ⊢
    exact h.unique ((raw_second z f v w).const_mul c)

theorem hessianAt_deriv (z : Q) (f : Integrated) (v w : Fields J) :
    HasDerivAt (fun t => region.calculus.pair (momentumAt (region.calculus.vary z v t) f) w)
      (region.calculus.pair (hessianAt z f v) w) 0 := raw_second z f v w

@[simp] theorem hessianAt_label (z : Q) (a : L) :
    hessianAt z (ofLabel a) = region.calculus.hessian z a := by
  apply LinearMap.ext
  intro v
  apply region.calculus.separate
  intro w
  have h := hessianAt_deriv z (ofLabel a) v w
  simp_rw [momentumAt_label] at h
  exact h.unique (region.calculus.dmom z v a w)

theorem hessianAt_symm (z : Q) (f : Integrated) (v w : Fields J) :
    region.calculus.pair (hessianAt z f v) w = region.calculus.pair (hessianAt z f w) v := by
  obtain ⟨a,rfl⟩ := ofLabel_surjective f
  rw [hessianAt_label]
  exact region.calculus.symm z a v w

#print axioms hessianAt_deriv
#print axioms hessianAt_label
#print axioms hessianAt_symm
end ADM.Quantum.HJ
