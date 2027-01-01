import ChernPolynomialBase

/-! # Polynomial image of products, conjugation and all three constraints -/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler HJ Weight Polynomial
open scoped ComplexConjugate
set_option maxHeartbeats 910000
set_option synthInstance.maxHeartbeats 200000

theorem polynomial_mul (p q : Test) :
    polynomial ⟨waveMul p.val q.val,waveMul_mem p.property q.property⟩ =
      polynomial p * polynomial q := by
  apply real_ext
  intro t
  rw [polynomial_eval, eval_mul, polynomial_eval, polynomial_eval]
  exact (character_spec t).mul p.property q.property

theorem polynomial_conj (p : Test) :
    polynomial ⟨waveConj p.val,waveConj_mem p.property⟩ =
      (polynomial p).map (starRingEnd ℂ) := by
  apply real_ext
  intro t
  rw [polynomial_eval, (character_spec t).conjugation p.property, eval_map,
    ← polynomial_eval]
  simpa only [Complex.conj_ofReal] using
    (Polynomial.eval₂_hom (p := polynomial p) (starRingEnd ℂ) (t:ℂ)).symm

theorem polynomial_square (p : Test) :
    polynomial ⟨waveMul (waveConj p.val) p.val,
      waveMul_mem (waveConj_mem p.property) p.property⟩ =
      (polynomial p).map (starRingEnd ℂ) * polynomial p := by
  exact (polynomial_mul ⟨_,waveConj_mem p.property⟩ p).trans
    (congrArg (· * polynomial p) (polynomial_conj p))

theorem polynomial_normal (r : ℝ) (u : Interaction) (Λ : ℝ) (N : R) (p : Test) :
    polynomial ((stable r).normalOp u Λ N p) = 0 :=
  (polynomial_zero_iff _).mpr fun t => (constraints t p).1 u Λ N

theorem polynomial_tangent (r : ℝ) (Y : Vec R) (p : Test) :
    polynomial ((stable r).tangentOp Y p) = 0 :=
  (polynomial_zero_iff _).mpr fun t => (constraints t p).2.1 Y

theorem polynomial_deform (r : ℝ) (N M : R) (p : Test) :
    polynomial ((stable r).deformOp N M p) = 0 :=
  (polynomial_zero_iff _).mpr fun t => (constraints t p).2.2 N M

#print axioms polynomial_mul
#print axioms polynomial_conj
#print axioms polynomial_square
#print axioms polynomial_normal
#print axioms polynomial_tangent
#print axioms polynomial_deform
end ADM.Quantum.Chern
