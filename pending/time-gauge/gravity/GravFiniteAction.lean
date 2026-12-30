import GravFiniteWard

/-! # The quotient action of every finite word is multiplication by a Chern polynomial -/
noncomputable section
namespace ADM.Quantum.GravStationary.Local
open TorusSpace Wheeler HJ Weight Polynomial
open Stationary (Critical)
open HalfFock (P)
open HalfFock.Variance
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2400

variable (u : Interaction) (r : Critical u)

def gravityOnly (p : ℂ[X]) : Bivariate := p.map C

theorem gravityOnly_eval (p : ℂ[X]) (w : ℝ) :
    (gravityOnly p).eval (C (w:ℂ)) = C (p.eval (w:ℂ)) := by
  rw [gravityOnly,eval_map,eval₂_at_apply]

def freeze (p : Bivariate) : ℂ[X] := p.map (evalRingHom 0)

theorem freeze_eval (p : Bivariate) (w : ℝ) :
    (freeze p).eval (w:ℂ) = (p.eval (C (w:ℂ))).eval 0 := by
  have e := eval₂_at_apply (p:=p) (evalRingHom (0:ℂ)) (C (w:ℂ))
  rw [show (evalRingHom (0:ℂ)) (C (w:ℂ)) = w from eval_C,← eval_map] at e
  exact e

def action (A : Operator u) : ℂ[X] := freeze (universal u r (A (start _)))

theorem acts_by {A : Operator u} (h : Built u r A) (d : respects u r A)
    (p : Test u) :
    universal u r (A p) = gravityOnly (action u r A) * universal u r p := by
  apply real_ext
  intro w
  obtain ⟨z,e⟩ := at_profile u r h d w
  rw [eval_mul,gravityOnly_eval,action,freeze_eval,universal_eval,universal_eval,universal_eval,
    e,e,physical_unit,eval_smul,eval_one,smul_eq_mul,mul_one,C_mul']

/-- An operator respects the constraint span exactly when it has a
Chern-only action. Only the forward direction needs the finite-word hypothesis. -/
theorem respects_iff {A : Operator u} (h : Built u r A) :
    respects u r A ↔ ∀ p ∈ constraints u r, A p ∈ constraints u r := by
  constructor
  · intro d p hp
    rw [in_constraints,acts_by u r h d,(in_constraints u r p).mp hp,mul_zero]
  · intro d Z p
    exact (in_constraints u r _).mp (d _ ((in_constraints u r _).mpr
      ((universal_joint u r).2 Z p)))

theorem phase_lift (p : ℂ[X]) :
    ∃ A, Built u r A ∧ ∀ q, universal u r (A q) = gravityOnly p * universal u r q := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨A,d,e⟩ := ha
    obtain ⟨B,g,f⟩ := hb
    refine ⟨A+B,.add d g,fun q => ?_⟩
    rw [LinearMap.add_apply,map_add,e,f,← add_mul,gravityOnly,gravityOnly,gravityOnly,
      Polynomial.map_add]
  | monomial n z =>
    induction n with
    | zero =>
      refine ⟨z • 1,.scale _ .one,fun q => ?_⟩
      rw [LinearMap.smul_apply,Module.End.one_apply,map_smul,gravityOnly,monomial_zero_left,
        map_C,C_mul']
      apply Polynomial.ext
      intro k
      rw [coeff_smul,coeff_smul,smul_eq_mul,C_mul']
    | succ n ih =>
      obtain ⟨A,d,e⟩ := ih
      refine ⟨theta u * A,.comp (theta_built u r) d,fun q => ?_⟩
      rw [Module.End.mul_apply,universal_theta,e,← mul_assoc,gravityOnly,gravityOnly,
        ← X_mul_monomial,Polynomial.map_mul,map_X]
#print axioms gravityOnly_eval
#print axioms freeze_eval
#print axioms acts_by
#print axioms respects_iff
#print axioms phase_lift
end ADM.Quantum.GravStationary.Local
