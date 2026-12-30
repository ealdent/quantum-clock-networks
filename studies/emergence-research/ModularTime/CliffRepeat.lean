import ModularTime.CliffTest

noncomputable section
namespace ModularTime.Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {A B : Op H} {c : ℝ} {x : H}

def surplus (A B : Op H) (c : ℝ) (x : H) :=
  ‖yes A (yes B (yes A x))‖^2 - 2*weight c*‖yes B (yes A x)‖^2 + weight c^2*‖yes A x‖^2

theorem exact_surplus (a : Bit A) (b : Bit B) (c : ℝ) (x : H) :
    surplus A B c x = ‖yes A (defect A B c x)‖^2/16 := by
  have p : ⟪yes A x,yes A (yes B (yes A x))⟫_ℂ = (‖yes B (yes A x)‖^2:ℝ) := by
    rw [← a.flip,a.proj,b.square]
  have t := congrArg (fun y => ‖y‖^2) (compressed a B c x)
  dsimp only at t
  rw [norm_sub_sq (𝕜 := ℂ),norm_smul,norm_smul,
    ← inner_conj_symm,inner_smul_left,p] at t
  simp only [Complex.norm_real,Real.norm_eq_abs,
    RCLike.conj_re,RCLike.re_to_complex,Complex.conj_ofReal,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_pow,sq_abs,mul_zero,sub_zero] at t
  norm_num at t
  unfold surplus
  linarith

theorem exposed (a : Bit A) (b : Bit B) (c : ℝ) (x : H) :
    surplus A B c x + surplus (-A) B (-c) x = ‖defect A B c x‖^2/16 := by
  rw [exact_surplus a b,exact_surplus a.neg b,opposite,map_neg,norm_neg]
  set y := defect A B c x
  have z : ⟪yes A y,yes (-A) y⟫_ℂ = 0 := by
    have l : yes A (yes (-A) y)=0 := by
      rw [show yes (-A) y=y-yes A y by rw [eq_sub_iff_add_eq,add_comm,split],
        map_sub,a.proj,sub_self]
    rw [a.flip,l,inner_zero_right]
  have s := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ z
  rw [split] at s
  linarith

theorem force (a : Bit A) (b : Bit B)
    (u : surplus A B c x = 0) (v : surplus (-A) B (-c) x = 0) :
    defect A B c x = 0 := by
  have r := exposed a b c x
  rw [u,v,zero_add,eq_comm,div_eq_zero_iff] at r
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (r.resolve_right (by norm_num)))

theorem next (a : Bit A) (b : Bit B) (u : defect A B c x = 0) :
    ‖yes B (yes A x)‖^2 = weight c * ‖yes A x‖^2 := by
  have z := compressed a B c x
  rw [u,map_zero,smul_zero,sub_eq_zero] at z
  have w := congrArg (fun y => ⟪yes A x,y⟫_ℂ) z
  dsimp only at w
  rw [← a.flip,a.proj,b.square,inner_smul_right,a.flip,a.proj,a.square,← Complex.ofReal_mul] at w
  exact Complex.ofReal_injective w

end ModularTime.Clifford

