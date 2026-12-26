import ClockFlow.DateGuess

/-! A sequence of later dates with bounded sums of centered correlations
approximates the current state. No finite-rank assumption on measurements. -/
noncomputable section
namespace ClockFlow.DateGuess
open Finset
variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Finset ℤ} {v : ℤ → H} {a c : ℂ} {i : ℤ} {C : ℝ}

theorem correlations (w : ℤ → H)
    (budget : ∀ l ∈ S, ∑ j ∈ S, (inner ℂ (w l) (w j)).re ≤ C) :
    ‖∑ j ∈ S, w j‖^2 ≤ S.card*C := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp only [sum_inner,inner_sum,map_sum]
  rw [sum_comm]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum budget

def centered (v : ℤ → H) (i : ℤ) (c : ℂ) (l : ℤ) := v (i+l)-c • v i

theorem averaging (unit : a * S.card * c = 1)
    (budget : ∀ l ∈ S, ∑ j ∈ S,
      (inner ℂ (centered v i c l) (centered v i c j)).re ≤ C) :
    ‖v i - filterState v (fun _ => a) S i‖^2 ≤ ‖a‖^2*(S.card*C) := by
  have id : a • ∑ j ∈ S, centered v i c j =
      filterState v (fun _ => a) S i - v i := by
    simp only [filterState, centered, sum_sub_distrib, sum_const, smul_sub, smul_sum]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, unit, one_smul]
  rw [norm_sub_rev, ← id, norm_smul, mul_pow]
  exact mul_le_mul_of_nonneg_left (correlations _ budget) (sq_nonneg _)

theorem coefficient (S : Finset ℤ) (c : ℂ) (h : c ≠ 0) (s : S.Nonempty) :
    let a := ((S.card:ℂ)*c)⁻¹
    a*S.card*c = 1 ∧ ∑ _j ∈ S, ‖a‖^2 = 1/((S.card:ℝ)*‖c‖^2) := by
  have p := card_pos.mpr s
  dsimp only
  constructor
  · rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr p.ne') h)]
  · rw [sum_const, nsmul_eq_mul, norm_inv, norm_mul, Complex.norm_natCast]
    field_simp

theorem coverage (n : ℕ) (k : ℕ) (err weight B : ℝ) (p : 0 < n) (q : 0 < k)
    (e : k*err ≤ B) (w : k*weight ≤ B) {P : ℝ}
    (score : P ≤ n*(2*err) + 2*weight*(2*n)) : P/n ≤ 6*B/k := by
  have pn : (0:ℝ) < n := by exact_mod_cast p
  have pk : (0:ℝ) < k := by exact_mod_cast q
  rw [div_le_div_iff₀ pn pk]
  linarith only [mul_le_mul_of_nonneg_right score pk.le,
    mul_le_mul_of_nonneg_right e pn.le, mul_le_mul_of_nonneg_right w pn.le]

end ClockFlow.DateGuess
