import OscillatorCore

/-! # Ordered Weyl operators in the existing Gaussian Hilbert space -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


theorem B_add_left (f g h : R) : B (f+g) h = B f h + B g h := by
  rw [B_symm,B_add,B_symm h f,B_symm h g]

theorem B_smul_left (f h : R) (t : ℝ) : B (t • f) h = t * B f h := by
  rw [B_symm,B_smul,B_symm h f]

theorem B_zero_left (f : R) : B 0 f = 0 := by rw [B_symm,B_zero]

/-- Product ordering chosen for exp(+i(x Q + y P)), with Q variance 1,
P variance 1/4. The phase removes the ordering dependence. -/
def mixed (x y : R) (ψ : Space) : Space :=
  Complex.exp (Complex.I * B x y / 2) • U (-x) (T (-y) ψ)

theorem mixed_add (x y u v : R) (ψ : Space) :
    mixed x y (mixed u v ψ) =
      Complex.exp (Complex.I * (B y u - B x v) / 2) • mixed (x+u) (y+v) ψ := by
  unfold mixed
  rw [map_smul,weyl,map_smul,map_smul,U_add,T_add,←neg_add,←neg_add]
  simp only [smul_smul,←Complex.exp_add,B_add,B_add_left,B_neg_left,B_neg]
  rw [B_symm u y]
  congr 2
  ring

theorem mixed_zero (ψ : Space) : mixed 0 0 ψ = ψ := by
  simp only [mixed,neg_zero,T_zero,U_zero,B_zero,mul_zero,zero_div,Complex.exp_zero,one_smul]

theorem mixed_inv (x y : R) (ψ : Space) : mixed (-x) (-y) (mixed x y ψ) = ψ := by
  rw [mixed_add,neg_add_cancel,neg_add_cancel,B_neg_left,B_neg_left,B_symm y x,
    sub_self,mul_zero,zero_div,Complex.exp_zero,one_smul,mixed_zero]

theorem mixed_norm (x y : R) (ψ : Space) : ‖mixed x y ψ‖ = ‖ψ‖ := by
  rw [mixed,norm_smul,Complex.norm_exp,B]
  simp

def mixedUnitary (x y : R) : Unitary where
  toFun := mixed x y
  map_add' a b := by rw [mixed,map_add,map_add,smul_add]; rfl
  map_smul' c a := by rw [mixed,map_smul,map_smul,smul_comm]; rfl
  invFun := mixed (-x) (-y)
  left_inv := mixed_inv x y
  right_inv := by simpa only [neg_neg] using mixed_inv (-x) (-y)
  norm_map' := mixed_norm x y

theorem mixed_move (x y : R) (ψ ϕ : Space) :
    ⟪mixed x y ψ,ϕ⟫_ℂ = ⟪ψ,mixed (-x) (-y) ϕ⟫_ℂ := by
  have h := (mixedUnitary x y).inner_map_map ψ (mixed (-x) (-y) ϕ)
  change ⟪mixed x y ψ,mixed x y (mixed (-x) (-y) ϕ)⟫_ℂ = _ at h
  rw [show mixed x y (mixed (-x) (-y) ϕ) = ϕ by
    simpa only [neg_neg] using mixed_inv (-x) (-y) ϕ] at h
  exact h

theorem mixed_vacuum (x y : R) :
    ⟪embed 1,mixed x y (embed 1)⟫_ℂ =
      Complex.exp (-(B x x + B y y / 4)/2) := by
  rw [mixed,inner_smul_right,←U_move,U_embed,T_embed,translate_one,inner_smul_right,
    ←kernel_apply,kernel_vacuum,amplitude,exponent,map_neg,Complex.conj_I,neg_neg,
    B_neg_left,B_neg,B_neg,←Complex.exp_add,←Complex.exp_add]
  congr 1
  linear_combination (B x x/2) * Complex.I_sq

#print axioms mixed_add
#print axioms mixedUnitary
#print axioms mixed_move
#print axioms mixed_vacuum
end ADM.Quantum.HalfFock.Oscillator
