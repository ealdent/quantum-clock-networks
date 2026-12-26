import ClockFlow.Latch

/-! Spectral concentration from imperfect persistent registration.
Rotate the unit clock step to put the atom being tested at one. -/
noncomputable section
namespace ClockFlow.Latch
open Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {δ p : ℝ} {s : Finset ℕ} {v : ℕ → H}

theorem total (diag : ∀ i ∈ s, ‖v i‖ = 1)
    (off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (inner ℂ (v i) (v j)).re ≤ δ) :
    ‖∑ i ∈ s, v i‖^2 ≤ s.card * (1+((s.card:ℝ)-1)*δ) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  have w (i) (hi : i ∈ s) :
      ∑ j ∈ s, (inner ℂ (v i) (v j)).re ≤ 1+((s.card:ℝ)-1)*δ := by
    calc
      _ ≤ ∑ j ∈ s, ((if j=i then 1-δ else 0)+δ) := by
        refine sum_le_sum fun j hj => ?_
        by_cases e : j=i
        · simp [e,inner_self_eq_norm_sq_to_K,diag i hi]
        · simpa [e] using off i hi j hj (Ne.symm e)
      _ = _ := by simp [sum_add_distrib,hi]; ring
  simp only [sum_inner,inner_sum,map_sum]
  rw [sum_comm]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum w

theorem bound (f : H) (same : ∀ i ∈ s, (inner ℂ f (v i)).re = p)
    (hf : ‖f‖^2 = p) (diag : ∀ i ∈ s, ‖v i‖ = 1)
    (off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (inner ℂ (v i) (v j)).re ≤ δ)
    (ne : s.Nonempty) : (s.card:ℝ)*p ≤ 1+((s.card:ℝ)-1)*δ := by
  have u := total diag off
  have l := (norm_inner_le_norm (𝕜 := ℂ) f (∑ i ∈ s, v i))
  have g := (Complex.re_le_norm _).trans l
  rw [inner_sum,Complex.re_sum,sum_congr rfl same,sum_const,nsmul_eq_mul] at g
  by_cases h : p = 0
  · rw [h,mul_zero]
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans u)
      (by exact_mod_cast card_pos.mpr ne)
  have j : 0 < p := lt_of_le_of_ne (hf ▸ sq_nonneg ‖f‖) (Ne.symm h)
  have q : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr ne
  have r := pow_le_pow_left₀ (by positivity) g 2
  rw [mul_pow ‖f‖,hf] at r
  apply le_of_mul_le_mul_left _ (mul_pos q j)
  nlinarith only [r,mul_le_mul_of_nonneg_left u j.le]

theorem crest (h : ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, p-ε ≤ x ∧ x ≤ δ) : p ≤ δ := by
  by_contra! g
  obtain ⟨x,u,v⟩ := h ((p-δ)/2) (by linarith)
  linarith

theorem uniform_weight {N : ℝ} (n : 1 ≤ N) (l : 0 ≤ δ) (r : δ ≤ 1) :
    let p := (1 + (N-1)*δ)/N
    let q := (1-δ)/N
    0 ≤ p ∧ 0 ≤ q ∧ p + (N-1)*q = 1 ∧ p-q = δ := by
  intro p q
  have e : 0 < N := by linarith
  unfold p q
  refine ⟨div_nonneg (by nlinarith) e.le,div_nonneg (by linarith) e.le,?_,?_⟩ <;>
    field_simp <;> ring

end ClockFlow.Latch
