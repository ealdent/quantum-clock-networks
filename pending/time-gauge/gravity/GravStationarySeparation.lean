import GravStationaryStates

/-! # Sharp ordered states already separate all physical classes -/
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

theorem gaussian_separation (p : Test u) :
    p ∈ constraints u r ↔ ∀ w a : ℝ, gaussian u r w a p = 0 := by
  simp only [in_constraints,universal_zero_iff,physical_at,poly_zero_iff]
  rfl

theorem ordered_separation (p : Test u) :
    p ∈ constraints u r ↔
      ∀ J : Test u →ₗ[ℂ] ℂ, Joint u r J → OrderPositive J → J (start _) = 1 → J p = 0 := by
  constructor
  · intro hp J hj _ _
    exact (constraints_le u r J).mpr hj hp
  intro h
  apply (gaussian_separation u r p).mpr
  intro w a
  obtain ⟨hj,_,ho,hu⟩ := gaussian_state u r w a
  exact h _ hj ho hu

theorem independent_values (w v : ℝ) (hv : 0 ≤ v) :
    ∃ J : Test u →ₗ[ℂ] ℂ, Joint u r J ∧ Sharp u w J ∧ OrderPositive J ∧
      J (start _) = 1 ∧ J (theta u (start _)) = (w:ℂ) ∧
      J (scalarSection u (HalfFock.field 1 ^ 2)) = (v:ℂ) := by
  obtain ⟨hj,hw,ho,h1⟩ := gaussian_state u r w (Real.sqrt v)
  refine ⟨_,hj,hw,ho,h1,?_,?_⟩
  · rw [hw,h1,smul_eq_mul,mul_one]
  rw [gaussian_eval,universal_scalar,poly_sq_unit,eval_C,eval_X,
    ← Complex.ofReal_pow,Real.sq_sqrt hv]

#print axioms gaussian_separation
#print axioms ordered_separation
#print axioms independent_values
end ADM.Quantum.GravStationary
