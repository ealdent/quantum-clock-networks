import TwoPhysical

/-! # The exact algebraic quotient by normal and spatial images -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open HalfFock (P)
open HalfFock.Variance Polynomial
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

variable {u : Interaction} (r : Independent u) (Λ : ℝ)

def constraints : Submodule ℂ (Test u) :=
  (⨆ N, LinearMap.range (normalOp r Λ N)) ⊔ (⨆ Y, LinearMap.range (spatialOp r Y))

theorem constraints_le {E : Type*} [AddCommGroup E] [Module ℂ E] (J : Test u →ₗ[ℂ] E) :
    constraints r Λ ≤ LinearMap.ker J ↔ Joint r Λ J := by
  rw [constraints,sup_le_iff,iSup_le_iff,iSup_le_iff]
  constructor
  · rintro ⟨hn,hs⟩
    exact ⟨fun N p => hn N ⟨p,rfl⟩,fun Y p => hs Y ⟨p,rfl⟩⟩
  · intro h
    constructor
    · rintro N _ ⟨p,rfl⟩
      exact h.1 N p
    · rintro Y _ ⟨p,rfl⟩
      exact h.2 Y p

theorem constraints_eq : constraints r Λ = LinearMap.ker (physical r Λ) := by
  refine le_antisymm ((constraints_le r Λ _).mpr (physical_joint r Λ)) ?_
  intro p hp
  by_contra h
  obtain ⟨F,hF,hk⟩ := Submodule.exists_le_ker_of_notMem (K := ℂ) (V := Test u) (v := p) (p := constraints r Λ) h
  obtain ⟨G,rfl⟩ := (joint_iff r Λ).mp ((constraints_le r Λ F).mp hk)
  exact hF (by rw [LinearMap.comp_apply,LinearMap.mem_ker.mp hp,map_zero])

private def induced {E : Type*} [AddCommGroup E] [Module ℂ E]
    (W : Submodule ℂ E) (F : E →ₗ[ℂ] ℂ[X]) (e : W = LinearMap.ker F)
    (h : Function.Surjective F) : (E ⧸ W) ≃ₗ[ℂ] ℂ[X] :=
  (Submodule.quotEquivOfEq _ _ e).trans (F.quotKerEquivOfSurjective h)

/-- The linear isomorphism from the test space modulo constraint images onto ℂ[X]. -/
def quotient :=
  induced (E := Test u) (constraints r Λ) (physical r Λ) (constraints_eq r Λ) (physical_surj r Λ)

private theorem induced_mk {E : Type*} [AddCommGroup E] [Module ℂ E]
    (W : Submodule ℂ E) (F : E →ₗ[ℂ] ℂ[X]) (e : W = LinearMap.ker F)
    (h : Function.Surjective F) (p : E) :
    induced W F e h (W.mkQ p) = F p := rfl

def quotient_mk :=
  induced_mk (E := Test u) (constraints r Λ) (physical r Λ) (constraints_eq r Λ)
    (physical_surj r Λ)

theorem in_constraints (p : Test u) : p ∈ constraints r Λ ↔ physical r Λ p = 0 := by
  rw [constraints_eq,LinearMap.mem_ker]

theorem weak_structure (N M : R) (p : Test u) : structureOp r N M p ∈ constraints r Λ :=
  (in_constraints r Λ _).mpr (physical_structure r Λ N M p)

theorem not_ideal :
    geometric u (HalfFock.field 1) ∈ constraints r Λ ∧
      Weight.insert (geometry u 1) (geometric u (HalfFock.field 1)) ∉ constraints r Λ := by
  rw [in_constraints,in_constraints,← geometric_field,physical_geo,physical_geo,
    poly_field,← sq,poly_sq_unit]
  exact ⟨rfl,X_ne_zero⟩

#print axioms constraints_le
#print axioms constraints_eq
#print axioms quotient_mk
#print axioms weak_structure
#print axioms not_ideal
end ADM.Quantum.Two
