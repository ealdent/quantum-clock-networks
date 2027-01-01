import MomentMean

/-! # Shifted powers with exact lower-index cancellation -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Filter HJ
open scoped Topology Polynomial
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2130

variable {Y : R} {a b : ℝ} {α : ℂ} {F : ℕ → ℕ →₀ ℂ}

theorem exponent_nat_neg (pos : ∀ x, 0 < eval x Y) (k : ℕ) (x : Point) :
    exponent (-(k:ℂ)) Y pos x = ((eval x Y:ℂ)^k)⁻¹ := by
  rw [exponent_apply,neg_mul,Complex.exp_neg,Complex.exp_nat_mul,←Complex.ofReal_exp,
    Real.exp_log (pos x)]

theorem shift_power (A : R) (pos : ∀ x, 0 < eval x Y) (j k : ℕ) (h : k ≤ j) :
    asComplex A * exponent (-(k:ℂ)) Y pos * asComplex (Y^j) = asComplex (A * Y^(j-k)) := by
  apply ContinuousMap.ext
  intro x
  have ne := Complex.ofReal_ne_zero.mpr (pos x).ne'
  rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,asComplex_apply,asComplex_apply,
    asComplex_apply,exponent_nat_neg,map_mul,map_pow,map_pow,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_pow,pow_sub₀ _ ne h]
  ring

theorem shift_exponent (A : R) (pos : ∀ x, 0 < eval x Y) (α : ℂ) (k : ℕ) :
    asComplex A * exponent (-(k:ℂ)) Y pos * exponent α Y pos =
      asComplex A * exponent (α-(k:ℂ)) Y pos := by
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.mul_apply,exponent_apply,mul_assoc,←Complex.exp_add]
  rw [show -(k:ℂ) * (Real.log (eval x Y):ℂ) + α * (Real.log (eval x Y):ℂ) =
    (α-(k:ℂ)) * (Real.log (eval x Y):ℂ) by ring]

/-- The first k indices need no negative natural exponent. Their
coefficients vanish before the sum and the limit are formed. -/
theorem shift_sum (A : R) (pos : ∀ x, 0 < eval x Y) (k : ℕ)
    (f : ℂ[X]) (hf : ∀ j : ℕ, j < k → f.eval (j:ℂ) = 0) (B : ℕ →₀ ℂ) :
    (asComplex A * exponent (-(k:ℂ)) Y pos) *
      B.sum (fun j c => (c * f.eval (j:ℂ)) • asComplex (Y^j)) =
    B.sum (fun j c => (c * f.eval (j:ℂ)) • asComplex (A * Y^(j-k))) := by
  rw [Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro j _
  rw [mul_smul_comm]
  by_cases h : k ≤ j
  · rw [shift_power A pos j k h]
  · apply ContinuousMap.ext
    intro x
    simp only [ContinuousMap.smul_apply,smul_eq_mul,hf j (lt_of_not_ge h),mul_zero,zero_mul]

theorem Approximates.shifted (h : Approximates α a b F)
    (hy : ∀ x, eval x Y ∈ Set.Icc a b) (pos : ∀ x, 0 < eval x Y)
    (A : R) (k : ℕ) (f : ℂ[X]) (hf : ∀ j : ℕ, j < k → f.eval (j:ℂ) = 0) :
    Tendsto (fun n => (F n).sum (fun j c => (c * f.eval (j:ℂ)) • asComplex (A * Y^(j-k))))
      atTop (𝓝 (f.eval α • (asComplex A * exponent (α-(k:ℂ)) Y pos))) := by
  have e := (h.polynomial hy pos f).const_mul (asComplex A * exponent (-(k:ℂ)) Y pos)
  rw [mul_smul_comm,shift_exponent] at e
  exact e.congr' (Eventually.of_forall fun n => shift_sum A pos k f hf _)

theorem Approximates.integrated (h : Approximates α a b F)
    (hy : ∀ x, eval x Y ∈ Set.Icc a b) (pos : ∀ x, 0 < eval x Y)
    (A : R) (k : ℕ) (f : ℂ[X]) (hf : ∀ j : ℕ, j < k → f.eval (j:ℂ) = 0) :
    Tendsto (fun n => (F n).sum (fun j c => (c * f.eval (j:ℂ)) * (avg (A * Y^(j-k)):ℂ)))
      atTop (𝓝 (f.eval α * mean (asComplex A * exponent (α-(k:ℂ)) Y pos))) := by
  have e := (mean.continuous.tendsto _).comp (h.shifted hy pos A k f hf)
  simpa only [Function.comp_def,map_finsuppSum,map_smul,smul_eq_mul,mean_real] using e

#print axioms shift_sum
#print axioms Approximates.shifted
#print axioms Approximates.integrated
end ADM.Quantum.Response.Mellin
