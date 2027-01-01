import HalfVarianceHilbert

/-! # The adjoint depends on the inner product

The same variance operator which is bounded and symmetric on the
physical quotient has no lift symmetric even against the single
kinematic vacuum. An arbitrary polynomial multiplier cannot realize it.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Variance
open TorusSpace
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 930000
set_option synthInstance.maxHeartbeats 230000

theorem moment_unit (p : P) : moment 1 p = expect p := by
  have he : rescale 1 p = p := HalfFock.ext fun h => by rw [rescale_val,one_smul]
  rw [moment_apply,he]

theorem vacuum_inner (p : P) : ⟪embed 1,embed p⟫_ℂ = moment 1 p := by
  have e : adj 1 = 1 := by simpa only [map_one,lit_one] using adj_lit 1
  rw [embed_inner,form_apply,e,one_mul,moment_unit]

theorem represents_iff (p q : P) :
    V (rig p) = rig q ↔ ∀ a : ℝ, moment a q = (a:ℂ)^2 * moment a p := by
  rw [V_rig,eq_comm,rig_eq,poly_eq_iff]
  simp only [moment_liftVar]

theorem vacuum_preserved {A : P → P} (h : ∀ p, V (rig p) = rig (A p)) (p : P) :
    ⟪embed 1,embed (A p)⟫_ℂ = ⟪embed 1,embed p⟫_ℂ := by
  rw [vacuum_inner,vacuum_inner,(represents_iff _ _).mp (h p),Complex.ofReal_one,one_pow,
    one_mul]

theorem vacuum_moved {A : P → P} (h : ∀ p, V (rig p) = rig (A p)) : A 1 ≠ 1 := by
  intro he
  have k := (represents_iff _ _).mp (h 1) 0
  rw [he,moment_one,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at k
  exact one_ne_zero k

theorem no_kinematic_symmetric {A : P → P} (h : ∀ p, V (rig p) = rig (A p)) :
    ¬ ∀ p, ⟪embed (A 1),embed p⟫_ℂ = ⟪embed 1,embed (A p)⟫_ℂ := by
  intro hs
  apply vacuum_moved h
  apply embed_injective
  apply test_ext
  intro p
  rw [← inner_conj_symm,← inner_conj_symm (embed p) (embed 1),hs,vacuum_preserved h]

theorem no_multiplier (b : P) : ¬ ∀ p, V (rig p) = rig (b*p) := by
  intro h
  have hb : b = 1 := by
    apply embed_injective
    apply test_ext
    intro p
    have e := vacuum_preserved (A:=fun p => b*p) h (adj p)
    rw [vacuum_inner,vacuum_inner,moment_unit,moment_unit,mul_comm b] at e
    rw [embed_inner,embed_inner,form_apply,form_apply,mul_one,e]
  exact vacuum_moved (A:=fun p => b*p) h (by simpa only [mul_one] using hb)

#print axioms represents_iff
#print axioms no_kinematic_symmetric
#print axioms no_multiplier
end ADM.Quantum.HalfFock.Variance
