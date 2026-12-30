import GravStationaryFactor

/-! # Exact algebraic quotient by the enlarged domain's constraint images -/
noncomputable section
namespace ADM.Quantum.GravStationary
open TorusSpace Wheeler HJ Weight
open Half (generator Low)
open HalfFock (P)
open Stationary (Critical)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

open Polynomial HalfFock.Variance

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
    (W : Submodule ℂ A) (P : A →ₗ[ℂ] Bivariate)
    (h : W ≤ LinearMap.ker P)
    (universal : ∀ J : A →ₗ[ℂ] (A ⧸ W), W ≤ LinearMap.ker J →
      ∃ F : Bivariate →ₗ[ℂ] (A ⧸ W), F.comp P = J) :
    W = LinearMap.ker P := by
  obtain ⟨F,e⟩ := universal W.mkQ (by rw [Submodule.ker_mkQ])
  refine le_antisymm h ?_
  intro p hp
  rw [← Submodule.Quotient.mk_eq_zero]
  change W.mkQ p = 0
  rw [← e,LinearMap.comp_apply,LinearMap.mem_ker.mp hp,map_zero]

theorem constraints_eq : constraints u r = LinearMap.ker (universal u r) := by
  apply maximal (A := Test u) _ _ ((constraints_le u r _).mpr (universal_joint u r))
  intro J hJ
  exact (joint_iff u r).mp ((constraints_le u r J).mp hJ)

private def induced {E : Type*} [AddCommGroup E] [Module ℂ E]
    (W : Submodule ℂ E) (F : E →ₗ[ℂ] Bivariate) (e : W = LinearMap.ker F)
    (h : Function.Surjective F) : (E ⧸ W) ≃ₗ[ℂ] Bivariate :=
  (Submodule.quotEquivOfEq _ _ e).trans (F.quotKerEquivOfSurjective h)

/-- A linear equivalence. Multiplication of arbitrary representatives
does not descend, as shown by `not_ideal`. -/
def quotient := induced (E := Test u) (constraints u r) (universal u r)
  (constraints_eq u r) (universal_surj u r)

private theorem induced_mk {E : Type*} [AddCommGroup E] [Module ℂ E]
    (W : Submodule ℂ E) (F : E →ₗ[ℂ] Bivariate) (e : W = LinearMap.ker F)
    (h : Function.Surjective F) (p : E) :
    induced W F e h (W.mkQ p) = F p := rfl

def quotient_mk :=
  induced_mk (E := Test u) (constraints u r) (universal u r) (constraints_eq u r)
    (universal_surj u r)

theorem in_constraints (p : Test u) : p ∈ constraints u r ↔ universal u r p = 0 := by
  rw [constraints_eq,LinearMap.mem_ker]

theorem weak_structure (N M : R) (p : Test u) : structureOp u N M p ∈ constraints u r :=
  (in_constraints u r _).mpr (universal_structure u r N M p)

theorem intersection :
    (⨅ w : ℝ, LinearMap.ker (physical u r w)) = constraints u r := by
  ext p
  simp only [Submodule.mem_iInf,LinearMap.mem_ker,in_constraints,universal_zero_iff]

/-- The unsmeared gravitational multiplier descends and has no torsion. -/
theorem theta_mem_iff (p : Test u) : theta u p ∈ constraints u r ↔ p ∈ constraints u r := by
  rw [in_constraints,in_constraints,universal_theta,mul_eq_zero]
  exact or_iff_right X_ne_zero

theorem coeff_finite (s : Finset ℕ) (p : ℕ → Stationary.Test u) {n : ℕ} (hn : n ∈ s) :
    (universal u r (∑ i ∈ s, lift u i (p i))).coeff n = Stationary.physical u r (p n) := by
  rw [map_sum,finset_sum_coeff]
  simp only [universal_lift,coeff_monomial]
  simp [hn]

/-- No cancellation between powers of the gravitational label, even modulo all constraints. -/
theorem finite_iff (s : Finset ℕ) (p : ℕ → Stationary.Test u) :
    (∑ i ∈ s, lift u i (p i)) ∈ constraints u r ↔
      ∀ n ∈ s, p n ∈ Stationary.constraints u r := by
  rw [in_constraints]
  constructor
  · intro h n hn
    rw [Stationary.in_constraints,← coeff_finite u r s p hn,h,coeff_zero]
  intro he
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro n hn
  rw [universal_lift,(Stationary.in_constraints u r _).mp (he n hn),map_zero]

theorem not_ideal :
    scalarSection u (HalfFock.field 1) ∈ constraints u r ∧
      Weight.insert (clock u 1) (scalarSection u (HalfFock.field 1)) ∉ constraints u r := by
  rw [in_constraints,in_constraints,← scalar_field,universal_scalar,universal_scalar,
    poly_field,← sq,poly_sq_unit,map_zero]
  exact ⟨rfl,fun h => X_ne_zero (C_injective (h.trans (map_zero C).symm))⟩

#print axioms constraints_eq
#print axioms quotient_mk
#print axioms intersection
#print axioms finite_iff
#print axioms theta_mem_iff
#print axioms not_ideal
end ADM.Quantum.GravStationary
