import TorusSharpFreeCanonical

/-! # Number-state norms and vacuum correlations on the full neutral Hilbert space -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc neutral momentum ket ket_unit vacuum)
open NormalField (Op move)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

private theorem norm_amp_sq (n : ℕ) : ‖amp n‖ ^ 2 = (n : ℝ) := by
  rw [amp,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]

theorem norm_lower (i : Fin 5) (μ : Occ) :
    ‖j (lower i (e μ))‖ ^ 2 = (num i μ : ℝ) := by
  rw [lower_e,map_smul,norm_smul,j_e_unit,mul_one,norm_amp_sq]

theorem norm_raise (i : Fin 5) (μ : Occ) :
    ‖j (raise i (e μ))‖ ^ 2 = (num i μ : ℝ) + 1 := by
  rw [raise_e,map_smul,norm_smul,j_e_unit,mul_one,norm_amp_sq,Nat.cast_add,Nat.cast_one]

theorem ladder_orthogonal (i : Fin 5) (μ : Occ) :
    ⟪j (lower i (e μ)),j (raise i (e μ))⟫_ℂ = 0 := by
  rw [lower_e,raise_e,map_smul,map_smul,inner_smul_left,inner_smul_right,inner_e,
      if_neg (up_ne_down i μ).symm,mul_zero,mul_zero]

theorem Q_norm_sq (i : Fin 5) (μ : Occ) :
    ‖j (Q i (e μ))‖ ^ 2 = (2 * (num i μ : ℝ) + 1) / 4 := by
  rw [Q,LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,norm_smul,
      norm_div,norm_one,Complex.norm_ofNat,mul_pow,norm_add_sq (𝕜:=ℂ),
      ladder_orthogonal,norm_lower,norm_raise]
  simp only [map_zero]
  ring

theorem P_norm_sq (h : ℝ) (i : Fin 5) (μ : Occ) :
    ‖j (P h i (e μ))‖ ^ 2 = h^2 * (2 * (num i μ : ℝ) + 1) := by
  rw [P,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub,norm_smul,
      norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs,norm_sub_sq (𝕜:=ℂ),ladder_orthogonal,norm_lower,norm_raise]
  simp only [map_zero]
  ring

theorem num_empty (i : Fin 5) : num i empty = 0 := Multiset.count_zero _

theorem Q_ground (i : Fin 5) : Q i ground = (1/2 : ℂ) • e (up i empty) := by
  rw [Q,ground,LinearMap.smul_apply,LinearMap.add_apply,lower_e,raise_e,num_empty,
    amp_zero,zero_smul,zero_add,zero_add,amp_one,one_smul]

theorem P_ground (h : ℝ) (i : Fin 5) :
    P h i ground = (Complex.I * (h : ℂ)) • e (up i empty) := by
  rw [P,ground,LinearMap.smul_apply,LinearMap.sub_apply,lower_e,raise_e,num_empty,
    amp_zero,zero_smul,zero_sub,zero_add,amp_one,one_smul,neg_mul,neg_smul,smul_neg,neg_neg]

theorem first_moments (h : ℝ) (i : Fin 5) :
    ⟪vacuum,j (Q i ground)⟫_ℂ = 0 ∧ ⟪vacuum,j (P h i ground)⟫_ℂ = 0 := by
  have ne : empty ≠ up i empty := by
    intro eq
    have h' := congrArg (num i) eq
    rw [num_up,num_empty] at h'
    contradiction
  rw [← j_ground,Q_ground,P_ground,ground,map_smul,map_smul,inner_smul_right,
    inner_smul_right,inner_e,if_neg ne,mul_zero,mul_zero]
  exact ⟨rfl,rfl⟩

theorem single_quantum (i k : Fin 5) :
    ⟪j (e (up i empty)),j (e (up k empty))⟫_ℂ = if i = k then 1 else 0 := by
  rw [inner_e]
  by_cases h : i = k
  · subst k; rw [if_pos rfl,if_pos rfl]
  have hn : up i empty ≠ up k empty := by
    intro eq
    have hc := congrArg (num i) eq
    rw [num_up,num_up_ne h,num_empty] at hc
    contradiction
  rw [if_neg hn,if_neg h]

theorem second_moments (h : ℝ) (i k : Fin 5) :
    ⟪j (Q i ground),j (Q k ground)⟫_ℂ = (if i = k then 1/4 else 0) ∧
    ⟪j (P h i ground),j (P h k ground)⟫_ℂ = (if i = k then (h : ℂ)^2 else 0) ∧
    ⟪j (Q i ground),j (P h k ground)⟫_ℂ =
      (if i = k then Complex.I * (h : ℂ) / 2 else 0) := by
  simp only [Q_ground,P_ground,map_smul,inner_smul_left,inner_smul_right,single_quantum,
    map_div₀,map_one,map_ofNat,map_mul,Complex.conj_I,Complex.conj_ofReal]
  split
  · refine ⟨by norm_num,?_,by ring⟩
    linear_combination -((h:ℂ)^2) * Complex.I_sq
  · simp

theorem uncertainty (h : ℝ) (i : Fin 5) :
    ‖j (Q i ground)‖ * ‖j (P h i ground)‖ = |h| / 2 := by
  rw [Q_ground,P_ground,map_smul,map_smul,norm_smul,norm_smul,norm_div,
    norm_one,Complex.norm_ofNat,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,j_e_unit]
  ring

#print axioms Q_norm_sq
#print axioms P_norm_sq
#print axioms first_moments
#print axioms second_moments
#print axioms uncertainty

end ADM.Quantum.Sharp.Free
