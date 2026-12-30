import ModularTime.GowCCR

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Input
variable {w : Probe E} (x : Input w)
open Complex (I)

def xx := 2*‖x.A‖^2
def pp := 2*‖x.B‖^2
def xp := 2*(⟪x.A,x.B⟫_ℂ).re

theorem uncertainty : 1+x.xp^2 ≤ x.xx*x.pp := by
  have i := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℂ) x.A x.B) 2
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,x.imag] at i
  unfold xp xx pp
  linarith

theorem xx_pos : 0 < x.xx := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity)
  x.uncertainty) (by unfold pp; positivity)

def residual (r b : ℝ) := ((r:ℂ)-I*b) • x.A + I • x.B

def noise (r b : ℝ) := r*x.xx+(x.pp-2*b*x.xp+b^2*x.xx)/r-2

theorem residual_sq {r : ℝ} (p : 0 < r) (b : ℝ) :
    ‖x.residual r b‖^2 = r*x.noise r b/2 := by
  have g : ⟪x.B,x.A⟫_ℂ=(starRingEnd ℂ) ⟪x.A,x.B⟫_ℂ := (inner_conj_symm _ _).symm
  have i := congrArg Complex.re
    (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (x.residual r b))
  simp only [residual,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    g,inner_self_eq_norm_sq_to_K (𝕜:=ℂ) x.A,inner_self_eq_norm_sq_to_K (𝕜:=ℂ) x.B,map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,x.imag] at i
  unfold noise xx pp xp residual
  field_simp
  linarith only [i]

theorem equation (r b u : ℝ) :
    ⟪w.U (-u) x.ψ,x.residual r b⟫_ℂ-⟪x.residual r b,w.U u x.ψ⟫_ℂ =
      2*r*x.change u + u*x.χ u := by
  simp only [residual,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    map_sub,map_mul,Complex.conj_I,Complex.conj_ofReal,x.left_change]
  have c := x.commutator u
  unfold change at *
  linear_combination I*c + (-((u:ℂ)*x.χ u))*Complex.I_sq
end Input
end ModularTime.Gowdy

