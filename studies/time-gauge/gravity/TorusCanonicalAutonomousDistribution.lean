import TorusCanonicalAutonomousBits
/-! # Binomial law and a phase-blind read interval -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {d : ℕ}

theorem wave_blank (d : ℕ) (S : Face d) : programWave d 0 S = if S = ∅ then 1 else 0 := by
  by_cases he : S = ∅
  · subst S; simp [programWave,bit,low]
  rw [if_neg he]
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bit,hi,high])

theorem wave_coeff (d : ℕ) (t : ℝ) (S : Face d) :
    programWave d t S = high t ^ S.card * low t ^ (d - S.card) := by
  have hd : (Finset.univ.filter (fun i => i ∈ S)) = S := by ext; simp
  have hc : (Finset.univ.filter (fun i => i ∉ S)) = Finset.univ \ S := by ext; simp
  simp only [programWave,bit,Finset.prod_ite,hd,hc,Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]

theorem wave_probability (d : ℕ) (t : ℝ) (S : Face d) :
    ‖programWave d t S‖^2 =
    (Real.sin t ^ 2) ^ S.card * (1-Real.sin t ^ 2) ^ (d-S.card) := by
  have hc : 1-Real.sin t ^ 2 = Real.cos t ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
  have he : ‖Complex.exp (-Complex.I*t)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [wave_coeff,hc,norm_mul,mul_pow,norm_pow,norm_pow,pow_right_comm _ S.card,
    pow_right_comm _ (d-S.card)]
  simp only [high,low,norm_mul,he,one_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,sq_abs]

def Binomial (u : Face d → ℂ) (p : ℝ) : Prop :=
  ∀ S, ‖u S‖^2 = p^S.card * (1-p)^(d-S.card)

theorem uniform_mean (d : ℕ) :
    Binomial (fun _ : Face d => factor (Face d)) (1/2) := by
  intro S
  have e : (Fintype.card (Face d) : ℝ) = 2^d := by
    simp [Face,Fintype.card_finset]
  have h := balance (∅ : Face d)
  rw [e] at h
  rw [show 1-(1/2:ℝ) = 1/2 by norm_num,←pow_add,Nat.add_sub_of_le
    (by simpa using Finset.card_le_univ S : S.card ≤ d),div_pow,one_pow]
  exact (eq_div_iff (by positivity : (2:ℝ)^d ≠ 0)).mpr (by rw [mul_comm]; exact h)

theorem open_interval (t : ℝ) (ht : t ∈ Set.Icc (π/4) (3*π/4)) :
    Real.sin t ^ 2 ∈ Set.Icc (1/2:ℝ) 1 := by
  constructor
  · rw [Real.sin_sq_eq_half_sub]
    have he := Real.cos_nonpos_of_pi_div_two_le_of_le (x:=2*t)
      (by linarith [ht.1]) (by linarith [ht.2])
    linarith
  linarith [Real.cos_sq_add_sin_sq t,sq_nonneg (Real.cos t)]

#print axioms wave_blank
#print axioms wave_coeff
#print axioms wave_probability
#print axioms uniform_mean
#print axioms open_interval

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
