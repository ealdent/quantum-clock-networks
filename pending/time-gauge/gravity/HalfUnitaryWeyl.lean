import HalfUnitaryCameron

/-! # Exact Weyl covariance on the Hilbert completion -/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 240000

theorem weyl_kernel (f g : R) :
    (kernel (-f) (1/2) g (-Complex.I)).comp (translate f) =
      Complex.exp (Complex.I * B f g) • kernel (-g) (-Complex.I) f (1/2) := by
  refine ((kernel_tilt _ _ _ _).translate_by f).unique ((kernel_tilt _ _ _ _).scale _) ?_ ?_
  · intro a
    rw [B_neg_left,B_neg_left,B_symm a f]
    simp only [map_div₀,map_one,map_ofNat,map_neg,Complex.conj_I]
    ring
  · rw [LinearMap.comp_apply,translate_one,kernel_vacuum,LinearMap.smul_apply,smul_eq_mul,
      kernel_vacuum,← Complex.exp_add]
    congr 1
    simp only [exponent,B_neg_left,B_neg,B_symm g f,map_div₀,map_one,map_ofNat,map_neg,
      Complex.conj_I]
    ring

private theorem weyl_test (f g : R) (p q : P) :
    ⟪T (-f) (embed p),U g (embed q)⟫_ℂ =
      Complex.exp (Complex.I * B f g) * ⟪U (-g) (embed p),T f (embed q)⟫_ℂ := by
  rw [T_embed,T_embed,U_embed,U_embed,neg_neg,inner_smul_left,inner_smul_right,
    amplitude_real,amplitude_neg,wave_inner,wave_inner]
  have e := LinearMap.congr_fun (weyl_kernel f g) (adj p * translate (-f) q)
  rw [LinearMap.comp_apply,translate_mul,translate_adj,translate_add,add_neg_cancel,
    translate_zero,LinearMap.smul_apply,smul_eq_mul] at e
  rw [e,mul_left_comm]

/-- The sign follows T(f)p(h) ∝ p(h−f), U(g)p(h) = exp(−i B_g(h))p(h). -/
theorem weyl (f g : R) (x : Space) :
    T f (U g x) = Complex.exp (Complex.I * B f g) • U g (T f x) := by
  refine embed_dense.induction_on x
    (p:=fun y => T f (U g y) = Complex.exp (Complex.I * B f g) • U g (T f y))
    (isClosed_eq ((T f).continuous.comp (U g).continuous)
      ((continuous_const (y := Complex.exp (Complex.I * B f g))).smul
        ((U g).continuous.comp (T f).continuous))) ?_
  intro q
  apply test_ext
  intro p
  have h := weyl_test f g p q
  rw [T_move,U_move (-g),neg_neg,neg_neg] at h
  rw [inner_smul_right]
  exact h

#print axioms weyl_kernel
#print axioms weyl
end ADM.Quantum.HalfFock
