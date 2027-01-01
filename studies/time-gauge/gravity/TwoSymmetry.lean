import TwoPhysical

/-! # What any spatially symmetric representation loses before imposing the normals -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open HalfFock (P)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

variable {u : Interaction} (r : Independent u) (Λ : ℝ)
  {E : Type*} [AddCommGroup E] [Module ℂ E] {J : Test u →ₗ[ℂ] E}

def leadingOp (u : Interaction) (Λ : ℝ) (N : R) : Module.End ℂ (Test u) :=
  Weight.insert (matter u N) + ((2*Λ:ℝ):ℂ) • Weight.insert (geometry u N)

theorem leading_commute (M N : R) (p : Test u) :
    leadingOp u Λ N (leadingOp u Λ M p) = leadingOp u Λ M (leadingOp u Λ N p) := by
  apply OrderTest.ext
  intro z
  simp only [leadingOp,LinearMap.add_apply,LinearMap.smul_apply,
    Submodule.coe_smul_of_tower,Submodule.coe_add,Pi.smul_apply,Pi.add_apply,
    smul_eq_mul,insert_val,mult_apply]
  ring

theorem visible (hd : Drops J) (N : R) (p : Test u) :
    J (normalOp r Λ N p) = J (leadingOp u Λ N p) := by
  have e : J (kinetic N p) = 0 := hd.annihilates (kinetic_ideal N p)
  rw [split_normal,map_add,e,zero_add,map_add,hd (Half.subleading_low N),zero_add]
  rfl

theorem Drops.lead (hd : Drops J) (N : R) : Drops (J.comp (leadingOp u Λ N)) := by
  intro a ha q
  have ma := hd.after (matter u N) ha q
  have ga := hd.after (geometry u N) ha q
  rw [LinearMap.comp_apply] at ma ga
  rw [LinearMap.comp_apply,leadingOp,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,ma,ga,smul_zero,zero_add]

theorem Drops.commutes (hd : Drops J) (N M : R) (p : Test u) :
    J (normalOp r Λ N (normalOp r Λ M p)) = J (normalOp r Λ M (normalOp r Λ N p)) := by
  have h (a b : R) := visible r Λ (Drops.lead Λ hd a) b p
  simp only [LinearMap.comp_apply] at h
  rw [visible r Λ hd,visible r Λ hd,h,h,leading_commute]

theorem Drops.structure_zero (hd : Drops J) (N M : R) (p : Test u) :
    J (structureOp r N M p) = 0 := by
  have e := congrArg J (bracket r 0 N M p)
  erw [map_sub J,map_smul,Drops.commutes r 0 hd,sub_self] at e
  exact (smul_eq_zero.mp e.symm).resolve_left Complex.I_ne_zero

theorem universal {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : Test u →ₗ[ℂ] K)
    (hs : ∀ X p q, ⟪T (spatialOp r X p),T q⟫_ℂ = ⟪T p,T (spatialOp r X q)⟫_ℂ)
    (N M : R) (p : Test u) :
    T (kinetic N p) = 0 ∧ T (structureOp r N M p) = 0 ∧
    T (normalOp r Λ N p) = T (leadingOp u Λ N p) := by
  have hd : Drops T := fun {_} => spatial_null r T hs
  exact ⟨hd.annihilates (kinetic_ideal N p),Drops.structure_zero r hd N M p,
    visible r Λ hd N p⟩

#print axioms leading_commute
#print axioms visible
#print axioms Drops.lead
#print axioms Drops.commutes
#print axioms Drops.structure_zero
#print axioms universal
end ADM.Quantum.Two
