import HalfStationaryPhysical

/-! # The space modulo actual constraint images is exactly ℂ[X] -/
noncomputable section
namespace ADM.Quantum.Stationary
open TorusSpace Wheeler HJ Weight Polynomial
open HalfFock.Variance
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

variable (u : Interaction) (r : Critical u)

def constraints : Submodule ℂ (Test u) :=
  (⨆ N, LinearMap.range (normalOp u N)) ⊔ (⨆ X, LinearMap.range (spatialOp u r X))

theorem constraints_le {E : Type*} [AddCommGroup E] [Module ℂ E] (J : Test u →ₗ[ℂ] E) :
    constraints u r ≤ LinearMap.ker J ↔ Joint u r J := by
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

private theorem maximal {A : Type*} [AddCommGroup A] [Module ℂ A]
    (W : Submodule ℂ A) (P : A →ₗ[ℂ] ℂ[X])
    (h : W ≤ LinearMap.ker P)
    (universal : ∀ J : A →ₗ[ℂ] (A ⧸ W), W ≤ LinearMap.ker J →
      ∃ F : ℂ[X] →ₗ[ℂ] (A ⧸ W), F.comp P = J) :
    W = LinearMap.ker P := by
  obtain ⟨F,e⟩ := universal W.mkQ (by rw [Submodule.ker_mkQ])
  refine le_antisymm h ?_
  intro p hp
  rw [← Submodule.Quotient.mk_eq_zero]
  change W.mkQ p = 0
  rw [← e,LinearMap.comp_apply,LinearMap.mem_ker.mp hp,map_zero]

theorem constraints_eq : constraints u r = LinearMap.ker (physical u r) := by
  apply maximal (A := Test u) _ _ ((constraints_le u r _).mpr (physical_joint u r))
  intro J hJ
  exact (joint_iff u r).mp ((constraints_le u r J).mp hJ)

private def induced {E : Type*} [AddCommGroup E] [Module ℂ E]
    (W : Submodule ℂ E) (F : E →ₗ[ℂ] ℂ[X]) (e : W = LinearMap.ker F)
    (h : Function.Surjective F) : (E ⧸ W) ≃ₗ[ℂ] ℂ[X] :=
  (Submodule.quotEquivOfEq _ _ e).trans (F.quotKerEquivOfSurjective h)

/-- A linear equivalence. Multiplication of arbitrary representatives
does not descend, as shown by `not_ideal`. -/
def quotient := induced (E := Test u) (constraints u r) (physical u r)
  (constraints_eq u r) (physical_surj u r)

private theorem induced_mk {E : Type*} [AddCommGroup E] [Module ℂ E]
    (W : Submodule ℂ E) (F : E →ₗ[ℂ] ℂ[X]) (e : W = LinearMap.ker F)
    (h : Function.Surjective F) (p : E) :
    induced W F e h (W.mkQ p) = F p := rfl

def quotient_mk :=
  induced_mk (E := Test u) (constraints u r) (physical u r) (constraints_eq u r)
    (physical_surj u r)

theorem in_constraints (p : Test u) : p ∈ constraints u r ↔ physical u r p = 0 := by
  rw [constraints_eq,LinearMap.mem_ker]

theorem weak_structure (N M : R) (p : Test u) : structureOp u N M p ∈ constraints u r :=
  (in_constraints u r _).mpr (physical_structure u r N M p)

theorem not_ideal :
    scalarSection u (HalfFock.field 1) ∈ constraints u r ∧
      Weight.insert (clock u 1) (scalarSection u (HalfFock.field 1)) ∉ constraints u r := by
  rw [in_constraints,in_constraints,← scalar_field,physical_scalar,physical_scalar,
    poly_field,← sq,poly_sq_unit]
  exact ⟨rfl,X_ne_zero⟩

#print axioms constraints_eq
#print axioms quotient_mk
#print axioms weak_structure
#print axioms not_ideal
end ADM.Quantum.Stationary
