import ChernPolynomial
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Polynomial quotient and its explicit configuration-space representatives

Each equivalence class has a representative that depends on the
configuration through the Chern–Simons label alone.
-/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler HJ Weight Polynomial
open scoped ComplexConjugate
set_option maxHeartbeats 910000
set_option synthInstance.maxHeartbeats 200000

/-- First isomorphism theorem for the common kernel of the characters. -/
def polynomialQuotient :=
  LinearMap.quotKerEquivOfSurjective (R := ℂ) (M := Test) (M₂ := ℂ[X])
    polynomial polynomial_surjective

theorem polynomialQuotient_mk (p : Test) :
    polynomialQuotient (Submodule.Quotient.mk p) = polynomial p := rfl

private theorem pure (P : ℂ[X]) :
    ∃ p : Test, polynomial p = P ∧ ∀ z, p.val.val z =
      P.eval (region.calculus.value z label : ℂ) := by
  induction P using Polynomial.induction_on with
  | C c =>
    refine ⟨c • (⟨seed,seed_mem Allowed⟩ : Test),?_,?_⟩
    · rw [map_smul, polynomial_seed, ← C_mul', mul_one]
    · intro z
      change c * seed.val z = _
      rw [seed_apply, mul_one, eval_C]
  | add a b ha hb =>
    obtain ⟨p,hp,ep⟩ := ha
    obtain ⟨q,hq,eq⟩ := hb
    refine ⟨p+q,by rw [map_add, hp, hq],?_⟩
    intro z
    change p.val.val z + q.val.val z = _
    rw [ep z, eq z, eval_add]
  | monomial n c h =>
    obtain ⟨p,hp,ep⟩ := h
    refine ⟨⟨mult label p.val,mult_mem label_allowed p.property⟩,?_,?_⟩
    · rw [polynomial_mult_label, hp, pow_succ, mul_comm X, mul_assoc]
    · intro z
      rw [mult_apply, ep z, pow_succ, ← mul_assoc, ← mul_comm X]
      simp only [eval_mul, eval_X]

def liftPolynomial : ℂ[X] →ₗ[ℂ] Test where
  toFun P := (pure P).choose
  map_add' P Q := by
    refine Subtype.ext (Subtype.ext (funext fun z => ?_))
    change (pure (P+Q)).choose.val.val z =
      (pure P).choose.val.val z + (pure Q).choose.val.val z
    rw [(pure _).choose_spec.2 z, (pure P).choose_spec.2 z, (pure Q).choose_spec.2 z,
      eval_add]
  map_smul' c P := by
    refine Subtype.ext (Subtype.ext (funext fun z => ?_))
    change (pure (c • P)).choose.val.val z = c • (pure P).choose.val.val z
    rw [(pure _).choose_spec.2 z, (pure P).choose_spec.2 z, eval_smul]

theorem polynomial_lift (P : ℂ[X]) : polynomial (liftPolynomial P) = P :=
  (pure P).choose_spec.1

theorem lift_eval (P : ℂ[X]) (z : Q) :
    (liftPolynomial P).val.val z = P.eval (region.calculus.value z label : ℂ) :=
  (pure P).choose_spec.2 z

theorem lift_mul (P Q : ℂ[X]) :
    liftPolynomial (P*Q) = ⟨waveMul (liftPolynomial P).val (liftPolynomial Q).val,
      waveMul_mem (liftPolynomial P).property (liftPolynomial Q).property⟩ := by
  refine Subtype.ext (Subtype.ext (funext fun z => ?_))
  rw [lift_eval, waveMul_apply, lift_eval, lift_eval, eval_mul]

theorem lift_conj (P : ℂ[X]) :
    liftPolynomial (P.map (starRingEnd ℂ)) =
      ⟨waveConj (liftPolynomial P).val,waveConj_mem (liftPolynomial P).property⟩ := by
  refine Subtype.ext (Subtype.ext (funext fun z => ?_))
  rw [lift_eval, waveConj_apply, lift_eval, eval_map]
  simpa only [Complex.conj_ofReal] using
    (Polynomial.eval₂_hom (p := P) (starRingEnd ℂ) (region.calculus.value z label:ℂ))

#print axioms polynomialQuotient
#print axioms polynomialQuotient_mk
#print axioms polynomial_lift
#print axioms lift_eval
#print axioms lift_mul
#print axioms lift_conj
end ADM.Quantum.Chern
