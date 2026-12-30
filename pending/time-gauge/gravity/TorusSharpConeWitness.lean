import TorusSharpConeWeight
import TorusSharpConeRaise

/-! # Explicit adjacent neutral number states with arbitrarily large shear means -/
noncomputable section
namespace ADM.Quantum.Sharp.Free.Cone
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable (i : Fin 5) (μ : Occ)

private theorem up_ne : up i μ ≠ μ := by
  intro h
  have hn := congrArg (num i) h
  rw [num_up] at hn
  omega

private theorem zero_number : ⟪j (e μ),j (Q i (e μ))⟫_ℂ = 0 := by
  rw [inner_e_j,coeff]
  have he : e μ (up i μ) = 0 := by simp [e,(up_ne i μ).symm]
  rw [he,mul_zero,add_zero]
  by_cases h : num i μ = 0
  · rw [h,amp_zero,zero_mul,mul_zero]
  have hd : μ ≠ down i μ := by
    intro hd
    have hn := congrArg (num i) hd
    rw [num_down] at hn
    omega
  simp [e,hd]

private theorem cross_number :
    ⟪j (e (up i μ)),j (Q i (e μ))⟫_ℂ = (1/2:ℂ) * amp (num i μ + 1) := by
  have h : Top i (e μ) μ := by
    refine ⟨by simp [e],fun ν hn => ?_⟩
    have hn' : μ ≠ ν := fun h => hn.ne (congrArg (num i) h)
    simp [e,hn']
  rw [inner_e_j,h.next_eq]
  simp [e]

private theorem cross_number' :
    ⟪j (e μ),j (Q i (e (up i μ)))⟫_ℂ = (1/2:ℂ) * amp (num i μ + 1) := by
  rw [← Q_sym i,← inner_conj_symm,cross_number, map_mul,conj_amp,map_div₀,map_one,map_ofNat]

/-- Relative sign +1 or -1. Both occupations are translation-neutral. -/
def adjacent (r : ℝ) : D := ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
  (e μ + (r:ℂ) • e (up i μ))

theorem adjacent_unit {r : ℝ} (hr : r^2 = 1) : ‖j (adjacent i μ r)‖ = 1 := by
  suffices he : ‖j (adjacent i μ r)‖ ^ 2 = 1 by
    nlinarith [norm_nonneg (j (adjacent i μ r))]
  rw [adjacent,map_smul,map_add,map_smul,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,div_pow,Real.sq_sqrt (by norm_num),norm_add_sq (𝕜 := ℂ),j_e_unit,norm_smul,
    j_e_unit,inner_smul_right,inner_e,if_neg (up_ne i μ).symm,mul_zero,mul_one,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,hr]
  norm_num

theorem adjacent_mean (r : ℝ) :
    quad (Q i) (adjacent i μ r) = r * Real.sqrt ((num i μ:ℝ)+1) / 2 := by
  simp only [quad,adjacent,map_smul,map_add,inner_smul_left,inner_smul_right,inner_add_left,
    inner_add_right,zero_number,cross_number,cross_number',Complex.conj_ofReal,mul_zero,
    add_zero,zero_add]
  simp only [amp,Nat.cast_add,Nat.cast_one,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re]
  norm_num
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination r * Real.sqrt ((num i μ:ℝ)+1) / 4 * h

theorem adjacent_large (C : ℝ) :
    ∃ μ : Occ, ∀ r : ℝ, r^2 = 1 →
      ‖j (adjacent i μ r)‖ = 1 ∧ C < r * quad (Q i) (adjacent i μ r) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4 * C^2)
  obtain ⟨ν,hν⟩ : ∃ ν, num i ν = n := by
    clear hn
    induction n with
    | zero => exact ⟨empty,num_empty _⟩
    | succ n ih =>
      obtain ⟨ν,hν⟩ := ih
      exact ⟨up i ν,by rw [num_up,hν]⟩
  refine ⟨ν,fun r hr => ⟨adjacent_unit _ _ hr,?_⟩⟩
  rw [adjacent_mean,← mul_div_assoc,← mul_assoc,← pow_two,hr,one_mul,hν]
  have h : 2 * C < Real.sqrt ((n:ℝ)+1) := by
    by_contra! he
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
    rw [Real.sq_sqrt (by positivity)] at this
    nlinarith
  linarith

#print axioms adjacent_mean
#print axioms adjacent_large

end ADM.Quantum.Sharp.Free.Cone
