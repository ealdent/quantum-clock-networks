import GravStationaryPolynomial

/-! # A section by explicit waves and universal factorization for arbitrary targets -/
noncomputable section
namespace ADM.Quantum.GravStationary
open TorusSpace Wheeler HJ Weight
open Half (generator Low)
open HalfFock (P)
open Stationary (Critical)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

open Polynomial
open HalfFock.Moments

variable (u : Interaction) (r : Critical u)

/-- For each power of the gravitational label, use the normalized even
moments of the unit-smear scalar as representatives of its coefficients. -/
def canonical : Bivariate →ₗ[ℂ] Test u :=
  Polynomial.lsum fun n => (lift u n).comp ((Stationary.scalarSection u).comp unitLift)

theorem canonical_monomial (n : ℕ) (f : ℂ[X]) :
    canonical u (monomial n f) = lift u n (Stationary.scalarSection u (unitLift f)) := by
  rw [canonical,Polynomial.lsum_apply]
  rw [Polynomial.sum_monomial_index]
  · rfl
  exact map_zero _

theorem canonical_power (n m : ℕ) :
    canonical u (monomial n (X^m)) =
      (pairings m)⁻¹ • lift u n (Stationary.scalarSection u (HalfFock.field 1 ^ (2*m))) := by
  rw [canonical_monomial,unitLift_power,map_smul,map_smul]

theorem canonical_theta (p : Bivariate) : canonical u (X * p) = theta u (canonical u p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add,map_add,map_add,hp,hq,map_add]
  | monomial n f => rw [X_mul_monomial,canonical_monomial,canonical_monomial,lift_succ]

theorem universal_canonical (p : Bivariate) : universal u r (canonical u p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | monomial n f => rw [canonical_monomial,universal_lift,Stationary.physical_scalar,
      poly_unitLift]

theorem universal_surj : Function.Surjective (universal u r) :=
  fun p => ⟨canonical u p,universal_canonical u r p⟩

theorem physical_canonical (w : ℝ) (p : Bivariate) :
    physical u r w (canonical u p) = p.eval (C (w:ℂ)) := by
  rw [← universal_eval,universal_canonical]

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {J : Test u →ₗ[ℂ] E}

theorem reconstruct (h : Joint u r J) :
    (J.comp (canonical u)).comp (universal u r) = J := by
  apply ext_lift u
  intro n p
  obtain ⟨F,e,_⟩ := old_factor u r h n
  have d (q : Stationary.Test u) : J (lift u n q) = F (Stationary.physical u r q) :=
    (LinearMap.congr_fun e q).symm
  rw [LinearMap.comp_apply,LinearMap.comp_apply,universal_lift,canonical_monomial,
    d,d p,Stationary.physical_scalar,poly_unitLift]

theorem joint_factor (h : Joint u r J) :
    ∃! F : Bivariate →ₗ[ℂ] E, F.comp (universal u r) = J := by
  refine ⟨J.comp (canonical u),reconstruct u r h,?_⟩
  intro G hg
  apply LinearMap.ext
  intro q
  rw [LinearMap.comp_apply,← hg,LinearMap.comp_apply,universal_canonical]

theorem joint_iff : Joint u r J ↔ ∃ F : Bivariate →ₗ[ℂ] E, F.comp (universal u r) = J := by
  refine ⟨fun h => (joint_factor u r h).exists,?_⟩
  rintro ⟨F,rfl⟩
  constructor
  · intro N q
    rw [LinearMap.comp_apply,(universal_joint u r).1,map_zero]
  · intro X q
    rw [LinearMap.comp_apply,(universal_joint u r).2,map_zero]

/-- Testing against powers of the scalar and gravitational labels suffices. -/
theorem joint_ext {K : Test u →ₗ[ℂ] E} (hj : Joint u r J) (hk : Joint u r K)
    (he : ∀ n m : ℕ,
      J (lift u n (Stationary.scalarSection u (HalfFock.field 1 ^ (2*m)))) =
      K (lift u n (Stationary.scalarSection u (HalfFock.field 1 ^ (2*m))))) :
    J = K := by
  have e : J.comp (canonical u) = K.comp (canonical u) := by
    apply LinearMap.ext
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,hp,hq]
    | monomial n f =>
      induction f using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
      | monomial m c =>
        have h : monomial n (monomial m c) = c • monomial n (X^m : ℂ[X]) := by
          have h0 : monomial m c = c • (X^m : ℂ[X]) := by
            rw [← C_mul_X_pow_eq_monomial,C_mul']
          rw [h0]
          apply Polynomial.ext
          intro i
          rw [coeff_monomial,coeff_smul,coeff_monomial]
          split <;> simp
        rw [h,map_smul,map_smul,LinearMap.comp_apply,LinearMap.comp_apply,
          canonical_power,map_smul,map_smul,he]
  rw [← reconstruct u r hj,← reconstruct u r hk,e]

#print axioms canonical_power
#print axioms universal_canonical
#print axioms universal_surj
#print axioms reconstruct
#print axioms joint_factor
#print axioms joint_iff
#print axioms joint_ext
end ADM.Quantum.GravStationary
