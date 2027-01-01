import TorusQuadraticNet

/-! # A two-parameter family of physical isometric star-automorphisms. -/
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

variable (w : Window u a) (p q r : Reading a)

theorem common_region (P Q : instruments) :
    ∃ A, Supported A P.val ∧ Supported A Q.val :=
  ⟨region P ∪ region Q,(region_ok P).1.mono Finset.subset_union_left,
    (region_ok Q).1.mono Finset.subset_union_right⟩

theorem evolveOp_add (P Q : instruments) :
    evolveOp w p q (P+Q) = evolveOp w p q P + evolveOp w p q Q := by
  obtain ⟨A,h,k⟩ := common_region P Q
  apply Subtype.ext
  change (evolveOp w p q (P+Q)).val = (evolveOp w p q P).val + (evolveOp w p q Q).val
  rw [evolveOp_apply w p q (P+Q) (h.add k),evolveOp_apply w p q P h,evolveOp_apply w p q Q k]
  exact transport_add ..

theorem evolveOp_mul (P Q : instruments) :
    evolveOp w p q (P*Q) = evolveOp w p q P * evolveOp w p q Q := by
  obtain ⟨A,h,k⟩ := common_region P Q
  apply Subtype.ext
  change (evolveOp w p q (P*Q)).val = (evolveOp w p q P).val * (evolveOp w p q Q).val
  rw [evolveOp_apply w p q (P*Q) (h.mul k),evolveOp_apply w p q P h,evolveOp_apply w p q Q k]
  exact transport_mul ..

theorem evolveOp_star (P : instruments) :
    evolveOp w p q (star P) = star (evolveOp w p q P) := by
  apply Subtype.ext
  change (evolveOp w p q (star P)).val = star (evolveOp w p q P).val
  rw [evolveOp_apply w p q (star P) (region_ok P).2,evolveOp_apply w p q P (region_ok P).1]
  exact transport_star ..

theorem evolveOp_smul (z : ℂ) (P : instruments) :
    evolveOp w p q (z • P) = z • evolveOp w p q P := by
  apply Subtype.ext
  change (evolveOp w p q (z • P)).val = z • (evolveOp w p q P).val
  rw [evolveOp_apply w p q (z • P) ((region_ok P).1.scale z),
    evolveOp_apply w p q P (region_ok P).1]
  exact transport_scale ..

def dynamics : instruments ≃⋆ₐ[ℂ] instruments where
  toFun := evolveOp w p q
  invFun := evolveOp w q p
  left_inv P := (evolveOp_comp w q p q P).trans (evolveOp_self w q P)
  right_inv P := (evolveOp_comp w p q p P).trans (evolveOp_self w p P)
  map_add' := evolveOp_add w p q
  map_mul' := evolveOp_mul w p q
  map_star' := evolveOp_star w p q
  map_smul' := evolveOp_smul w p q

theorem dynamics_apply (P : instruments) {A : Finset Site} (h : Supported A P.val) :
    (dynamics w p q P).val = transport s c A p q P.val := evolveOp_apply w p q P h

theorem dynamics_norm (P : instruments) : ‖dynamics w p q P‖ = ‖P‖ :=
  transport_norm s c (region P) p q P.val

theorem dynamics_self (P : instruments) : dynamics w p p P = P := evolveOp_self w p P

theorem dynamics_comp (P : instruments) :
    dynamics w p q (dynamics w q r P) = dynamics w p r P := evolveOp_comp w p q r P
#print axioms common_region
#print axioms evolveOp_add
#print axioms evolveOp_mul
#print axioms evolveOp_star
#print axioms evolveOp_smul
#print axioms dynamics_apply
#print axioms dynamics_norm
#print axioms dynamics_self
#print axioms dynamics_comp

end ADM.Quantum.Osgood.Quadratic
