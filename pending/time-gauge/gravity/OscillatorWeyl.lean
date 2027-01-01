import OscillatorMixed

/-! # Canonically scaled Weyl fields and their dense-domain generators -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


/-- Symplectic form of the smearing pairs, in the real subfield. -/
def symp (f g u v : R) := B f v - B g u

def chi (κ s : ℝ) (f g : R) :=
  Complex.exp (-(s:ℂ) * (B f f + κ*B g g) / 2)

def twisted (κ s : ℝ) (f g u v : R) :=
  Complex.exp (Complex.I * symp f g u v / 2) * chi κ s (u-f) (v-g)

def W (m : ℝ) (f g : R) : Unitary :=
  mixedUnitary (amp m • f) ((2*m*amp m) • g)

theorem W_apply (m : ℝ) (f g : R) (ψ : Space) :
    W m f g ψ = mixed (amp m • f) ((2*m*amp m) • g) ψ := rfl

theorem W_zero (m : ℝ) (ψ : Space) : W m 0 0 ψ = ψ := by
  rw [W_apply,smul_zero,smul_zero,mixed_zero]

theorem W_move (m : ℝ) (f g : R) (ψ ϕ : Space) :
    ⟪W m f g ψ,ϕ⟫_ℂ = ⟪ψ,W m (-f) (-g) ϕ⟫_ℂ := by
  rw [W_apply,W_apply,mixed_move,smul_neg,smul_neg]

theorem W_add {m : ℝ} (hm : 0 < m) (f g u v : R) (ψ : Space) :
    W m f g (W m u v ψ) =
      Complex.exp (-Complex.I * symp f g u v / 2) • W m (f+u) (g+v) ψ := by
  rw [W_apply,W_apply,W_apply,mixed_add,smul_add,smul_add]
  simp only [symp,B_smul_left,B_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 3
  linear_combination Complex.I * (B g u - B f v) * scale_idC hm

theorem W_vacuum {m : ℝ} (hm : 0 < m) (f g : R) :
    ⟪embed 1,W m f g (embed 1)⟫_ℂ = chi (m^2) (floorVariance m) f g := by
  rw [W_apply,mixed_vacuum,chi,←amp_sq hm]
  simp only [B_smul_left,B_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  congr 1
  ring

theorem W_gram {m : ℝ} (hm : 0 < m) (f g u v : R) :
    ⟪W m f g (embed 1),W m u v (embed 1)⟫_ℂ = twisted (m^2) (floorVariance m) f g u v := by
  rw [W_move,W_add hm,inner_smul_right,W_vacuum hm,twisted,
    add_comm (-f),add_comm (-g),←sub_eq_add_neg,←sub_eq_add_neg,symp,symp,B_neg_left,B_neg_left]
  congr 3
  ring

theorem W_position (m : ℝ) (f : R) (ψ : Space) :
    W m f 0 ψ = U ((-amp m) • f) ψ := by
  rw [W_apply,mixed,smul_zero,B_zero,neg_zero,T_zero,neg_smul,
    mul_zero,zero_div,Complex.exp_zero,one_smul]

theorem W_momentum (m : ℝ) (g : R) (ψ : Space) :
    W m 0 g ψ = T ((-(2*m*amp m)) • g) ψ := by
  rw [W_apply,mixed,smul_zero,B_zero_left,neg_zero,U_zero,neg_smul,
    mul_zero,zero_div,Complex.exp_zero,one_smul]

theorem W_position_deriv (m : ℝ) (f : R) (p : P) :
    HasDerivAt (fun t : ℝ => W m (t • f) 0 (embed p))
      (Complex.I • embed (position m f p)) 0 := by
  simp_rw [W_position,smul_comm (-amp m)]
  convert U_generator ((-amp m) • f) p using 1
  rw [position_apply,field_smul,smul_mul_assoc,map_smul,map_smul,Complex.ofReal_neg]
  module

theorem W_momentum_deriv (m : ℝ) (g : R) (p : P) :
    HasDerivAt (fun t : ℝ => W m 0 (t • g) (embed p))
      (Complex.I • embed (momentum m g p)) 0 := by
  simp_rw [W_momentum,smul_comm (-(2*m*amp m))]
  convert T_generator ((-(2*m*amp m)) • g) p using 1
  rw [momentum_apply,drift,field_smul,smul_mul_assoc,d_smul,map_smul,map_smul,map_smul,
    smul_smul Complex.I,←mul_assoc,←mul_assoc,Complex.I_mul_I,map_sub,map_smul,
    Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  module

#print axioms W_add
#print axioms W_gram
#print axioms W_position_deriv
#print axioms W_momentum_deriv
end ADM.Quantum.HalfFock.Oscillator
