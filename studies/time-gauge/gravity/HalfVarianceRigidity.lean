import HalfVarianceTransport
import HalfVarianceSeparation
import HalfVarianceHilbert

/-! # Only constants are polynomial spatial invariants

This separates a genuine observable of the positive quotient from a
strongly commuting kinematic representative on all cylinder polynomials.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Variance
open TorusSpace
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 230000

/-- Every real component of the differential is represented by a smooth
test field, even though no topology is assumed on the polynomial algebra. -/
theorem gradient (p : P) (h : R) (u : ℂ →ₗ[ℝ] ℝ) :
    ∃ F : R, ∀ k : R, u ((d k p).val h) = avg (F*k) := by
  induction p using polys_induction generalizing u with
  | constant z =>
    refine ⟨0,fun k => ?_⟩
    rw [d_lit,zero_mul,map_zero]
    exact map_zero u
  | add p q ih ik =>
    obtain ⟨F,hF⟩ := ih u
    obtain ⟨G,hG⟩ := ik u
    refine ⟨F+G,fun k => ?_⟩
    rw [map_add,add_mul,map_add,← hF,← hG]
    exact map_add u _ _
  | step g p ih =>
    let v := u.comp ((LinearMap.mul ℂ ℂ (B g h)).restrictScalars ℝ)
    obtain ⟨F,hF⟩ := ih v
    refine ⟨u (p.val h) • g + F,fun k => ?_⟩
    rw [d_step,add_mul,map_add,smul_mul_assoc,map_smul,← hF]
    change u ((↑(avg (g*k)) : ℂ) • p.val h + B g h * (d k p).val h) =
      u (p.val h) * avg (g*k) + u (B g h * (d k p).val h)
    rw [Complex.coe_smul,map_add,map_smul,smul_eq_mul,mul_comm]

theorem invariant_d {p : P} (hp : ∀ X, D X p = 0) (r : R) : d r p = 0 := by
  obtain ⟨s,hs⟩ := finite_annihilator hp
  apply HalfFock.ext
  intro h
  have e (u : ℂ →ₗ[ℝ] ℝ) : u ((d r p).val h) = 0 := by
    obtain ⟨F,hF⟩ := gradient p h u
    have hf : F = 0 := by
      apply finite_tests_separate s
      intro k hk g
      rw [← hF,hs k hk g]
      exact map_zero u
    rw [hF,hf,zero_mul,map_zero]
  exact Complex.ext (e Complex.reLm) (e Complex.imLm)

theorem invariant_constant {p : P} (hp : ∀ X, D X p = 0) : p = lit (p.val 0) := by
  apply HalfFock.ext
  intro h
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => p.val (0+s • h)) 0 t := by
    simpa only [invariant_d hp] using HalfFock.deriv h 0 p t
  simpa only [one_smul,zero_smul,zero_add,lit_val] using
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0

theorem invariant_iff (p : P) : (∀ X, D X p = 0) ↔ ∃ z, p = lit z := by
  refine ⟨fun h => ⟨_,invariant_constant h⟩,?_⟩
  rintro ⟨z,rfl⟩
  exact fun X => D_lit X z

theorem no_invariant_representative (p : P) (h : rig p = V (rig 1)) :
    ¬ ∀ X, D X p = 0 := by
  intro hp
  rw [invariant_constant hp,V_rig] at h
  have hz := (rig_eq _ _).mp h
  rw [poly_lit,poly_liftVar,poly_one,mul_one] at hz
  have e0 := congrArg (Polynomial.eval (0:ℂ)) hz
  have e1 := congrArg (Polynomial.eval (1:ℂ)) hz
  rw [Polynomial.eval_C,Polynomial.eval_X] at e0 e1
  exact zero_ne_one (e0.symm.trans e1)

theorem no_strong_lift (A : Module.End ℂ P) (h : ∀ p, V (rig p) = rig (A p)) :
    ¬ ∀ X p, D X (A p) = A (D X p) := by
  intro ha
  apply no_invariant_representative (A 1) (h 1).symm
  intro X
  rw [ha,D_one,map_zero]

theorem weak_not_strong : ∃ X, D X (liftVar 1) ≠ liftVar (D X 1) := by
  by_contra! he
  apply no_invariant_representative (liftVar 1) (V_rig 1).symm
  intro X
  rw [he,D_one,map_zero]

theorem field_not_descending {f : R} (hf : f ≠ 0) :
    ¬ ∃ A : Physical → Physical, ∀ p, A (rig p) = rig (field f*p) := by
  rintro ⟨A,h⟩
  have e := h (field f)
  have h0 := h 0
  rw [mul_zero,map_zero] at h0
  rw [rig_field,h0] at e
  have he := (rig_zero_iff _).mp e.symm 1
  rw [moment_pair,Complex.ofReal_one,one_pow,one_mul,B_self] at he
  exact (Complex.ofReal_ne_zero.mpr (variance_pos hf).ne') he

#print axioms gradient
#print axioms invariant_constant
#print axioms no_invariant_representative
#print axioms no_strong_lift
#print axioms weak_not_strong
#print axioms field_not_descending
end ADM.Quantum.HalfFock.Variance
