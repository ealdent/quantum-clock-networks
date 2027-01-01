import ChernSolution
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.SMul

/-! # The polynomial represented by all Chern–Simons character values

Substitute X for the Chern–Simons atom and zero for the other generators.
This substitution is independent of the presentation since complex
polynomials coinciding on the real axis agree.
-/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler HJ Weight Polynomial
open scoped ComplexConjugate
set_option maxHeartbeats 910000
set_option synthInstance.maxHeartbeats 200000

theorem real_ext {P Q : ℂ[X]} (h : ∀ t : ℝ, P.eval (t:ℂ) = Q.eval (t:ℂ)) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro _ ⟨t,rfl⟩
  exact h t

open Classical in
private def substitute : Poly L → ℂ[X]
  | .lit r => C (r:ℂ)
  | .atom a => if a = label then X else 0
  | .add a b => substitute a + substitute b
  | .mul a b => substitute a * substitute b

private theorem substitute_eval (p : Poly L) (t : ℝ) :
    (substitute p).eval (t:ℂ) = (Poly.ev (assignment t) p : ℂ) := by
  induction p with
  | lit => simp [substitute]
  | atom a =>
    by_cases h : a = label <;> simp [substitute, assignment, h]
  | add | mul => simp_all [substitute]

private theorem representative (p : Test) :
    ∃ P : ℂ[X], ∀ t : ℝ, P.eval (t:ℂ) = character t p := by
  obtain ⟨a,b,ha,hb,hp⟩ := p.property
  refine ⟨substitute a + C Complex.I * substitute b,?_⟩
  intro t
  rw [character, evalAt_apply _ _ ha hb hp, eval_add, eval_mul, eval_C,
    substitute_eval, substitute_eval]

def polynomial : Test →ₗ[ℂ] ℂ[X] where
  toFun p := (representative p).choose
  map_add' p q := by
    apply real_ext
    intro t
    rw [(representative _).choose_spec, eval_add, (representative _).choose_spec,
      (representative _).choose_spec, map_add]
  map_smul' c p := by
    apply real_ext
    intro t
    rw [(representative _).choose_spec, eval_smul, (representative _).choose_spec,
      map_smul, RingHom.id_apply]

theorem polynomial_eval (p : Test) (t : ℝ) :
    (polynomial p).eval (t:ℂ) = character t p := (representative p).choose_spec t

theorem polynomial_eq_iff (p q : Test) :
    polynomial p = polynomial q ↔ ∀ t, character t p = character t q := by
  constructor
  · intro h t
    rw [← polynomial_eval, ← polynomial_eval, h]
  · intro h
    exact real_ext fun t => by rw [polynomial_eval, polynomial_eval, h t]

theorem polynomial_zero_iff (p : Test) :
    polynomial p = 0 ↔ ∀ t, character t p = 0 := by
  simpa only [map_zero] using polynomial_eq_iff p 0

theorem polynomial_seed : polynomial ⟨seed,seed_mem Allowed⟩ = 1 := by
  exact real_ext fun t => by rw [polynomial_eval, (character_spec t).unit, eval_one]

theorem polynomial_label : polynomial observable = X := by
  exact real_ext fun t => by rw [polynomial_eval, character_label, eval_X]

theorem polynomial_mult_label (p : Test) :
    polynomial ⟨mult label p.val, mult_mem label_allowed p.property⟩ = X * polynomial p := by
  apply real_ext
  intro t
  rw [polynomial_eval, eval_mul, eval_X, polynomial_eval, character,
    evalAt_mult _ label_allowed p.property, assignment_label]

theorem polynomial_mult_base {a : L} (ha : Base a) (p : Test) :
    polynomial ⟨mult a p.val, mult_mem (Or.inl ha : Allowed a) p.property⟩ = 0 := by
  apply (polynomial_zero_iff _).mpr
  exact fun t => (Silent.of_mult (consistent t) (ha.killed t) p.property).value _

theorem polynomial_surjective : Function.Surjective polynomial := by
  intro P
  induction P using Polynomial.induction_on with
  | C c =>
    refine ⟨c • (⟨seed,seed_mem Allowed⟩ : Test),?_⟩
    rw [map_smul, polynomial_seed, ← C_mul', mul_one]
  | add a b ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p+q,by rw [map_add, hp, hq]⟩
  | monomial n c h =>
    obtain ⟨p,hp⟩ := h
    refine ⟨⟨mult label p.val,mult_mem label_allowed p.property⟩,?_⟩
    rw [polynomial_mult_label, hp, pow_succ, mul_comm X, mul_assoc]

#print axioms real_ext
#print axioms polynomial_eval
#print axioms polynomial_eq_iff
#print axioms polynomial_zero_iff
#print axioms polynomial_seed
#print axioms polynomial_label
#print axioms polynomial_mult_label
#print axioms polynomial_mult_base
#print axioms polynomial_surjective
end ADM.Quantum.Chern
