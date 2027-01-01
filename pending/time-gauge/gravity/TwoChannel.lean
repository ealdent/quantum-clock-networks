import TwoSurface
import HalfVarianceMoment

/-! # Two distinct ways to insert residual observables into ADM tests

Geometry is measured with the bare volume half-density. The second
channel uses the scalar potential weighted by that same half-density.
At nonzero cosmological coupling we can calibrate either channel.
-/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open HalfFock (P)
open HalfFock.Variance (rescale rescale_field rescale_val rescale_lit)
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1150000

def geometric (u : Interaction) : P →ₗ[ℂ] Test u :=
  (Submodule.inclusion (domain_mono fun _ => Or.inl)).comp (Half.sectionMap bare)

def material (u : Interaction) : P →ₗ[ℂ] Test u :=
  (Submodule.inclusion (domain_mono fun _ => Or.inr)).comp (Half.sectionMap u)

variable {u : Interaction} (r : Independent u) (c : ℝ)

theorem geometric_at (p : P) (z : Q) :
    (geometric u p).val.val z = p.val (region.read z halfDensity) := by
  rw [← actual_bare]
  exact Half.section_val _ _ _

theorem material_at (p : P) (z : Q) :
    (material u p).val.val z =
      p.val (region.read z halfDensity * region.read z u.val) := by
  rw [← map_mul (region.read z)]
  exact Half.section_val _ _ _

theorem geometric_one (u : Interaction) : geometric u 1 = start _ := by
  erw [geometric,LinearMap.comp_apply,Half.section_one]
  rfl

theorem material_one (u : Interaction) : material u 1 = start _ := by
  erw [material,LinearMap.comp_apply,Half.section_one]
  rfl

theorem geometric_field (u : Interaction) (f : R) (p : P) :
    geometric u (HalfFock.field f * p) = Weight.insert (geometry u f) (geometric u p) := by
  erw [geometric,LinearMap.comp_apply,Half.section_step (Half.generator_allowed bare f) rfl]
  rfl

theorem material_field (u : Interaction) (f : R) (p : P) :
    material u (HalfFock.field f * p) = Weight.insert (matter u f) (material u p) := by
  erw [material,LinearMap.comp_apply,Half.section_step (Half.generator_allowed u f) rfl]
  rfl

theorem geometric_right (p : P) : surface r c (geometric u p) = p := by
  induction p using HalfFock.polys_induction with
  | constant z =>
    rw [show HalfFock.lit z = z • (1:P) by rw [← HalfFock.lit_mul,mul_one]]
    rw [map_smul,geometric_one,map_smul,surface_start]
  | add _ _ h k => rw [map_add,map_add,h,k]
  | step f _ h => rw [geometric_field,surface_geo r c (geometry u f) rfl,h]

theorem material_scaled (p : P) : surface r c (material u p) = rescale c p := by
  induction p using HalfFock.polys_induction with
  | constant z =>
    rw [rescale_lit,show HalfFock.lit z = z • (1:P) by rw [← HalfFock.lit_mul,mul_one]]
    rw [map_smul,material_one,map_smul,surface_start]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add]
  | step f _ h =>
    rw [material_field,surface_matter r c (matter u f) rfl,h,map_mul,rescale_field,
      smul_mul_assoc]

def calibrated (u : Interaction) (c : ℝ) : P →ₗ[ℂ] Test u :=
  (material u).comp (HalfFock.Variance.rescale c⁻¹).toLinearMap

theorem calibrated_right (hc : c ≠ 0) (p : P) :
    surface r c (calibrated u c p) = p := by
  erw [calibrated,LinearMap.comp_apply,material_scaled]
  apply HalfFock.ext
  intro h
  change p.val (c⁻¹ • c • h) = _
  rw [inv_smul_smul₀ hc]

#print axioms geometric_at
#print axioms material_at
#print axioms geometric_field
#print axioms material_field
#print axioms geometric_right
#print axioms material_scaled
#print axioms calibrated_right
end ADM.Quantum.Two
