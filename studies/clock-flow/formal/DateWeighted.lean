import ClockFlow.DateGuess

/-! Isolated correlation peaks whose cross moments factor. A finite
weighted approximation of the present from strictly later states. -/
noncomputable section
namespace ClockFlow.DateGuess
open Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Finset ℤ} {p : ℤ → ℝ} {v : ℤ → H} {i : ℤ} {W : ℝ}

structure Peaks (v : ℤ → H) (p : ℤ → ℝ) (i : ℤ) (S : Finset ℤ) : Prop where
  unit : ∀ j, ‖v j‖ = 1
  match₀ : ∀ j ∈ S, inner ℂ (v i) (v (i+j)) = (p j : ℂ)
  cross : ∀ j ∈ S, ∀ l ∈ S, j ≠ l →
    inner ℂ (v (i+j)) (v (i+l)) = (p j : ℂ) * (p l : ℂ)

def residual (v : ℤ → H) (p : ℤ → ℝ) (i j : ℤ) : H :=
  v (i+j) - (p j : ℂ) • v i

theorem residual_orthogonal (h : Peaks v p i S) {j l : ℤ} (a : j ∈ S) (b : l ∈ S)
    (d : j ≠ l) : inner ℂ (residual v p i j) (residual v p i l) = 0 := by
  have t : inner ℂ (v (i+j)) (v i) = (p j : ℂ) := by
    rw [← inner_conj_symm, h.match₀ j a, Complex.conj_ofReal]
  simp only [residual, inner_sub_left, inner_sub_right, inner_smul_right, inner_smul_left,
    h.cross j a l b d, h.match₀ l b, t, inner_self_eq_norm_sq_to_K, h.unit, Complex.conj_ofReal]
  simp

theorem residual_bound (h : Peaks v p i S) {j : ℤ} (a : j ∈ S) :
    ‖residual v p i j‖^2 ≤ 1 := by
  rw [residual,norm_sub_rev,norm_sub_sq (𝕜 := ℂ),norm_smul,inner_smul_left,
    h.match₀ j a,Complex.conj_ofReal, h.unit,h.unit,Complex.norm_real]
  simp [← Complex.ofReal_mul]
  nlinarith [sq_nonneg (p j)]

def weight (p : ℤ → ℝ) (W : ℝ) (j : ℤ) : ℂ := ↑(p j/W)

theorem weight_total (tot : ∑ j ∈ S, (p j)^2 = W) (pos : 0 < W) :
    ∑ j ∈ S, ‖weight p W j‖^2 = 1/W := by
  simp only [weight, Complex.norm_real, Real.norm_eq_abs,sq_abs,div_pow,
    ← sum_div,tot]
  field_simp

theorem synthesize (tot : ∑ j ∈ S, (p j)^2 = W) (pos : 0 < W) :
    ∑ j ∈ S, weight p W j • residual v p i j = filterState v (weight p W) S i - v i := by
  have rule : ∑ j ∈ S, weight p W j * (p j : ℂ) = 1 := by
    calc
      _ = ↑(∑ j ∈ S, p j ^ 2 / W) := by
        rw [Complex.ofReal_sum]
        apply sum_congr rfl
        intro j _
        simp only [weight, Complex.ofReal_div, Complex.ofReal_pow]
        ring
      _ = _ := by rw [← sum_div,tot,div_self pos.ne',Complex.ofReal_one]
  simp only [residual,smul_sub,smul_smul,sum_sub_distrib,← sum_smul,rule,one_smul,filterState]

theorem approximate (h : Peaks v p i S) (tot : ∑ j ∈ S, (p j)^2 = W) (pos : 0 < W) :
    ‖v i - filterState v (weight p W) S i‖^2 ≤ 1/W := by
  rw [norm_sub_rev,← synthesize tot pos,← weight_total tot pos]
  let w (j : ℤ) := weight p W j • residual v p i j
  change ‖∑ j ∈ S, w j‖^2 ≤ _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp only [sum_inner,inner_sum,map_sum]
  refine sum_le_sum fun j hj => ?_
  rw [sum_eq_single_of_mem j hj]
  · rw [inner_self_eq_norm_sq]
    dsimp only [w]
    rw [norm_smul,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (residual_bound h hj)
  · intro l hl d
    simp [w,inner_smul_left,inner_smul_right,residual_orthogonal h hl hj d]

end ClockFlow.DateGuess
