import TorusGravitonSequencePulse

/-! # Two exact Kraus arms from the real and imaginary parts of the meter pulse -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End)
open Sample (Hilbert signal)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {v w x y : Hilbert} {M : End}
  {a b d δ ε t s h T : ℝ} {n : ℕ}


def coeff (j : Bool) : ℂ := if j then 1/2 else -Complex.I/2

def arm (M : End) (j : Bool) : End :=
  coeff j • (pulse M).toLinearIsometry.toContinuousLinearMap +
  conj (coeff j) • (pulse M).symm.toLinearIsometry.toContinuousLinearMap

theorem arm_apply (M : End) (j : Bool) (x : Hilbert) :
    arm M j x = coeff j • pulse M x + conj (coeff j) • (pulse M).symm x := rfl

theorem arm_sa (M : End) (j : Bool) : IsSelfAdjoint (arm M j) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  change ⟪arm M j v,w⟫_ℂ = ⟪v,arm M j w⟫_ℂ
  have he (V : Motion) : ⟪V v,w⟫_ℂ = ⟪v,V.symm w⟫_ℂ := by
    rw [← V.inner_map_map v (V.symm w),LinearIsometryEquiv.apply_symm_apply]
  rw [arm_apply,arm_apply,inner_add_left,inner_add_right,inner_smul_left,inner_smul_left,
    inner_smul_right,inner_smul_right,starRingEnd_self_apply,he,he (pulse M).symm,
    LinearIsometryEquiv.symm_symm,add_comm]

private theorem conj_two : conj (2:ℂ) = 2 := by
  rw [show (2:ℂ) = 1 + 1 by norm_num,map_add,map_one]

theorem arm_iso (M : End) (x y : Hilbert) :
    ∑ j : Bool, ⟪arm M j x,arm M j y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [Fintype.sum_bool]
  simp only [arm_apply,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    LinearIsometryEquiv.inner_map_map,starRingEnd_self_apply]
  norm_num [coeff,Complex.conj_I,conj_two]
  ring_nf
  norm_num [Complex.I_sq]
  ring

def character (y : ℝ) (j : Bool) : ℂ :=
  if j then Real.cos (theta y) else Real.sin (theta y)

theorem character_eq (y : ℝ) (j : Bool) :
    character y j = coeff j * phase (theta y) + conj (coeff j) * conj (phase (theta y)) := by
  have e : phase (theta y) = (Real.cos (theta y):ℂ) + (Real.sin (theta y):ℂ) * Complex.I := by
    rw [phase,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  rw [e,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I]
  cases j <;> norm_num [character,coeff,Complex.conj_I,conj_two] <;> ring_nf
  norm_num [Complex.I_sq]

theorem character_unit (y : ℝ) : ∑ j, ‖character y j‖^2 = 1 := by
  rw [Fintype.sum_bool]
  change ‖(Real.cos (theta y):ℂ)‖^2 + ‖(Real.sin (theta y):ℂ)‖^2 = 1
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
    Real.cos_sq_add_sin_sq]

theorem coeff_norm (j : Bool) : ‖coeff j‖ = 1/2 := by cases j <;> norm_num [coeff,norm_div]

theorem arm_error (hm : IsSelfAdjoint M) (x : Hilbert) (y : ℝ) (j : Bool) :
    ‖arm M j x - character y j • x‖ ≤ ‖M x - (y:ℂ) • x‖/2 := by
  rw [arm_apply,character_eq,add_smul,mul_smul,mul_smul,
    add_sub_add_comm,← smul_sub,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Complex.norm_conj,coeff_norm]
  linarith [pulse_error hm x y,pulse_back_error hm x y]

def probe (M : End) (y : ℝ) : Instrument Bool where
  op := arm M
  amp := character y
  iso := arm_iso M
  unit := character_unit y

theorem probe_close (hm : IsSelfAdjoint M) (x : Hilbert) (y : ℝ)
    (ha : ‖M x - (y:ℂ) • x‖ ≤ a) : (probe M y).Close x a := by
  change ∑ i, ‖arm M i x - character y i • x‖^2 ≤ _
  have hb (j) := pow_le_pow_left₀ (norm_nonneg _) ((arm_error hm x y j).trans
    (div_le_div_of_nonneg_right ha (by norm_num))) 2
  rw [Fintype.sum_bool]
  nlinarith [hb true,hb false,sq_nonneg a]

theorem arm_lower (hm : IsSelfAdjoint M) (hc : ‖M‖ ≤ 1) (x : Hilbert) (j : Bool) :
    (Real.sqrt 2 / 2 - 1/2) * ‖x‖^2 ≤ Sample.ev x (arm M j) := by
  have h₀ : character 0 j = ((Real.sqrt 2 / 2:ℝ):ℂ) := by
    cases j <;> simp only [character,theta,zero_div,sub_zero,Real.cos_pi_div_four,
      Real.sin_pi_div_four,Bool.false_eq_true,if_false,if_true]
  have hd := arm_error hm x 0 j
  rw [h₀,Complex.ofReal_zero,zero_smul,sub_zero] at hd
  have hb := M.le_of_opNorm_le hc x
  rw [one_mul] at hb
  have hi := norm_inner_le_norm (𝕜:=ℂ) x (arm M j x - ((Real.sqrt 2 / 2:ℝ):ℂ) • x)
  have hi' := (Complex.abs_re_le_norm _).trans (hi.trans
    (mul_le_mul_of_nonneg_left (hd.trans (div_le_div_of_nonneg_right hb (by norm_num)))
      (norm_nonneg x)))
  rw [inner_sub_right,inner_smul_right,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at hi'
  have hx : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [hx] at hi'
  rw [Sample.ev_eq]
  linarith [(abs_le.mp hi').1]

theorem arm_positive (hm : IsSelfAdjoint M) (hc : ‖M‖ ≤ 1) (j : Bool) :
    Sample.Positive (arm M j) := by
  intro x
  have hg : 0 ≤ Real.sqrt 2 / 2 - 1/2 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  exact (mul_nonneg hg (sq_nonneg _)).trans (arm_lower hm hc x j)

#print axioms arm_positive
#print axioms arm_sa
#print axioms arm_iso
#print axioms probe_close

end ADM.Quantum.Osgood.Pair.Sequence
