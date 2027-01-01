import GravStationaryPhysical

/-!
# The bivariate polynomial of a test

The inner variable is scalar variance. The outer variable is the real
gravitational Chern–Simons value. The representation is determined by
evaluation at actual gravitational profiles.
-/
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
open HalfFock.Variance

abbrev Bivariate := Polynomial ℂ[X]

theorem real_ext {P Q : Bivariate} (he : ∀ w : ℝ, P.eval (C (w:ℂ)) = Q.eval (C (w:ℂ))) :
    P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : Function.Injective (fun w : ℝ => C (w:ℂ)) :=
    fun _ _ h => Complex.ofReal_injective (C_injective h)
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨w,rfl⟩
  exact he w

theorem at_monomial (n : ℕ) (f : ℂ[X]) (w : ℝ) :
    (monomial n f).eval (C (w:ℂ)) = (w:ℂ)^n • f := by
  rw [eval_monomial,← map_pow,mul_comm,C_mul']

variable (u : Interaction) (r : Critical u)

private theorem representative (p : Test u) :
    ∃ f : Bivariate, ∀ w : ℝ, f.eval (C (w:ℂ)) = physical u r w p := by
  refine lift_induction u (fun q => ∃ f : Bivariate, ∀ w : ℝ,
    f.eval (C (w:ℂ)) = physical u r w q) ?_ ?_ ?_ p
  · intro n q
    exact ⟨monomial n (Stationary.physical u r q),
      fun w => by rw [at_monomial,physical_lift]⟩
  · rintro p q ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun w => by rw [eval_add,ha,hb,map_add]⟩
  · rintro c p ⟨a,ha⟩
    exact ⟨c • a,fun w => by rw [eval_smul,ha,map_smul]⟩

def universal : Test u →ₗ[ℂ] Bivariate where
  toFun p := (representative u r p).choose
  map_add' p q := by
    apply real_ext
    intro w
    rw [(representative u r _).choose_spec,eval_add,(representative u r _).choose_spec,
      (representative u r _).choose_spec,map_add]
  map_smul' c p := by
    apply real_ext
    intro w
    rw [(representative u r _).choose_spec,eval_smul,(representative u r _).choose_spec,
      map_smul,RingHom.id_apply]

theorem universal_eval (p : Test u) (w : ℝ) :
    (universal u r p).eval (C (w:ℂ)) = physical u r w p :=
  (representative u r p).choose_spec w

theorem universal_eq_iff (p q : Test u) :
    universal u r p = universal u r q ↔ ∀ w, physical u r w p = physical u r w q := by
  constructor
  · intro he w
    rw [← universal_eval,← universal_eval,he]
  · intro he
    exact real_ext fun w => by rw [universal_eval,universal_eval,he]

theorem universal_zero_iff (p : Test u) :
    universal u r p = 0 ↔ ∀ w, physical u r w p = 0 := by
  simpa only [map_zero] using universal_eq_iff u r p 0

theorem universal_lift (n : ℕ) (p : Stationary.Test u) :
    universal u r (lift u n p) = monomial n (Stationary.physical u r p) :=
  real_ext fun w => by rw [universal_eval,physical_lift,at_monomial]

theorem universal_theta (p : Test u) :
    universal u r (theta u p) = X * universal u r p :=
  real_ext fun w => by rw [universal_eval,physical_theta,eval_mul,eval_X,universal_eval,C_mul']

theorem universal_scalar (p : P) : universal u r (scalarSection u p) = C (poly p) :=
  real_ext fun w => by rw [universal_eval,physical_scalar,eval_C]

theorem universal_unit : universal u r (start _) = 1 :=
  real_ext fun w => by rw [universal_eval,physical_unit,eval_one]

theorem universal_joint : Joint u r (universal u r) := by
  constructor
  · intro N p
    exact (universal_zero_iff u r _).mpr (fun w => (physical_joint u r w).1 N p)
  · intro X p
    exact (universal_zero_iff u r _).mpr (fun w => (physical_joint u r w).2 X p)

theorem universal_structure (N M : R) (p : Test u) :
    universal u r (structureOp u N M p) = 0 :=
  (universal_joint u r).1.structure_zero N M p

#print axioms real_ext
#print axioms universal_eval
#print axioms universal_lift
#print axioms universal_theta
#print axioms universal_scalar
#print axioms universal_joint
end ADM.Quantum.GravStationary
