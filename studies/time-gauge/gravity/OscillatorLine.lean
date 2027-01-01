import OscillatorUnitary

/-! # Identification of a unitary line by its infinitesimal action on polynomials

This uses the proved core property of Gaussian coordinate multiplication.
No integration theorem for formal commutators is assumed.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


theorem deriv_map (A : Unitary) {x : ℝ → Space} {v : Space} {t : ℝ}
    (hd : HasDerivAt x v t) : HasDerivAt (fun s => A (x s)) (A v) t :=
  (A.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ hd

structure Line where
  act : ℝ → Unitary
  zero : ∀ ψ, act 0 ψ = ψ
  add : ∀ t s ψ, act t (act s ψ) = act (t+s) ψ

namespace Line
variable (V : Line)

theorem derivative {x y : Space} (h : HasDerivAt (fun t => V.act t x) y 0) (t : ℝ) :
    HasDerivAt (fun s => V.act s x) (V.act t y) t := by
  have e := deriv_map (V.act t) h
  rw [hasDerivAt_iff_tendsto_slope_zero] at e ⊢
  simpa only [zero_add,V.zero,V.add] using e

variable {f : R}
  (h : ∀ p, HasDerivAt (fun t => V.act t (embed p)) ((-Complex.I) • embed (field f*p)) 0)

include h

theorem coordinate_graph (p : P) (t : ℝ) :
    (V.act t (embed p), V.act t (embed (field f*p))) ∈ fieldGraph f := by
  apply (graph_iff _ _ _).mpr
  intro q
  have k := (deriv_map (V.act t) (h p)).inner ℂ (h q)
  have comm (s : ℝ) : V.act t (V.act s (embed p)) = V.act s (V.act t (embed p)) := by
    rw [V.add,V.add,add_comm]
  simp only [comm,LinearIsometryEquiv.inner_map_map,V.zero,map_smul,inner_smul_left,
    inner_smul_right,map_neg,Complex.conj_I,neg_neg] at k
  have e := k.unique (hasDerivAt_const 0 (⟪V.act t (embed p),embed q⟫_ℂ))
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination e

theorem coordinate_overlap (p q : P) (t : ℝ) :
    ⟪V.act t (embed p),U (t • f) (embed q)⟫_ℂ = ⟪embed p,embed q⟫_ℂ := by
  have hd (s : ℝ) :
      HasDerivAt (fun r : ℝ => ⟪V.act r (embed p),U (r • f) (embed q)⟫_ℂ) 0 s := by
    have hf := V.coordinate_graph h p s
    have hu := (generator_iff f (U (s • f) (embed q)) (U (s • f) (embed (field f*q))) 0)
    have hg : (U (s • f) (embed q),U (s • f) (embed (field f*q))) ∈ fieldGraph f := by
      apply hu.mpr
      simp only [zero_smul,U_zero]
      have e := deriv_map (U (s • f)) (U_generator f q)
      simpa only [map_smul,U_add,add_comm (s • f)] using e
    have he : ⟪V.act s (embed (field f*p)),U (s • f) (embed q)⟫_ℂ =
        ⟪V.act s (embed p),U (s • f) (embed (field f*q))⟫_ℂ := by
      exact graph_induction f _ _ hg
        (C:=fun z => ⟪V.act s (embed (field f*p)),z.1⟫_ℂ = ⟪V.act s (embed p),z.2⟫_ℂ)
        (isClosed_eq (continuous_const.inner continuous_fst)
          (continuous_const.inner continuous_snd)) (graph_test f hf)
    have k := (V.derivative (h p) s).inner ℂ (U_deriv f q s)
    simpa only [map_smul,inner_smul_left,inner_smul_right,map_neg,Complex.conj_I,neg_neg,
      he,neg_mul,neg_add_cancel] using k
  have e := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [V.zero,zero_smul,U_zero] using e

theorem coordinate (t : ℝ) (ψ : Space) : V.act t ψ = U (t • f) ψ := by
  refine embed_dense.induction_on ψ (isClosed_eq (V.act t).continuous (U (t • f)).continuous) ?_
  intro p
  apply (U (t • f)).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply test_ext
  intro q
  rw [←inner_conj_symm,←inner_conj_symm (embed q) (embed p)]
  have e := (U (t • f)).inner_map_map ((U (t • f)).symm (V.act t (embed p))) (embed q)
  rw [LinearIsometryEquiv.apply_symm_apply,V.coordinate_overlap h] at e
  exact congrArg conj e.symm

end Line
#print axioms Line.coordinate_graph
#print axioms Line.coordinate
end ADM.Quantum.HalfFock.Oscillator
