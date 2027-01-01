import SplitKinExitExternal

/-! # The normalized kinetic detector -/
noncomputable section
namespace ADM.Split.FlatPair.Kin
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped ComplexConjugate
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}


def u (n : ℕ) : Finite.Space :=
  ((6 * Real.sqrt (count n) * count n : ℝ) : ℂ)⁻¹ •
    ∑ x : Cell n, Finite.embed (probe x)

private theorem scale_ne (n : ℕ) : ((6 * Real.sqrt (count n) * count n : ℝ) : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  have h := count_pos n
  positivity

theorem u_inner (n : ℕ) (v : Finite.Space) :
    ((6 * Real.sqrt (count n) * count n : ℝ) : ℂ) * ⟪u n, v⟫_ℂ =
      ∑ x : Cell n, ⟪Finite.embed (probe x), v⟫_ℂ := by
  rw [u, inner_smul_left, map_inv₀, Complex.conj_ofReal, mul_inv_cancel_left₀ (scale_ne n), sum_inner]

theorem u_probe (x : Cell n) :
    ⟪u n, Finite.embed (probe x)⟫_ℂ = ((6 * Real.sqrt (count n) : ℝ) : ℂ) := by
  apply mul_left_cancel₀ (scale_ne n)
  rw [u_inner]
  simp only [Finite.realizes.inner, probe_gram, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_ofNat (n := 6), ← Complex.ofReal_mul,
    ← Complex.ofReal_pow]
  congr 1
  linear_combination -36 * count n * Real.sq_sqrt (count_pos n).le

private theorem cardinal (n : ℕ) : (Fintype.card (Cell n) : ℂ) = (count n : ℂ) := by
  rw [← card_site, Complex.ofReal_natCast]

theorem u_norm (n : ℕ) : ‖u n‖ = 1 := by
  have hi : ⟪u n,u n⟫_ℂ = 1 := by
    nth_rw 2 [u]
    rw [inner_smul_right, inner_sum]
    simp only [u_probe, sum_const, card_univ, nsmul_eq_mul, cardinal]
    rw [mul_comm (count n : ℂ), ← Complex.ofReal_mul, inv_mul_cancel₀ (scale_ne n)]
  have he : (⟪u n, u n⟫_ℂ).re = ‖u n‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (u n)
  rw [hi, Complex.one_re] at he
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.symm.trans (one_pow 2).symm)

theorem u_common (n : ℕ) (v : Repeat.State) (b : ℂ)
    (h : ∀ x : Cell n, Grid.gram (probe x) v = b) :
    ((6 * Real.sqrt (count n) : ℝ) : ℂ) * ⟪u n,Finite.embed v⟫_ℂ = b := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (count_pos n).ne')
  rw [← mul_assoc, mul_comm (count n : ℂ), ← Complex.ofReal_mul, u_inner]
  simp only [Finite.realizes.inner, h, sum_const, card_univ, nsmul_eq_mul, cardinal]

theorem u_bound (n : ℕ) (v : Repeat.State) (C : ℝ)
    (h : ∀ x : Cell n, ‖Grid.gram (probe x) v‖ ≤ C) :
    ‖⟪u n, Finite.embed v⟫_ℂ‖ ≤ (6 * Real.sqrt (count n))⁻¹ * C := by
  have hc := count_pos n
  have hs : 0 < 6 * Real.sqrt (count n) := by positivity
  have h₀ := norm_sum_le univ (fun x : Cell n => ⟪Finite.embed (probe x), Finite.embed v⟫_ℂ)
  rw [← u_inner, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hs hc)] at h₀
  have hs' : (∑ x : Cell n, ‖⟪Finite.embed (probe x),Finite.embed v⟫_ℂ‖) ≤ ∑ _x : Cell n, C :=
    sum_le_sum fun x _ => by rw [Finite.realizes.inner]; exact h x
  have h₁ := h₀.trans hs'
  rw [sum_const, card_univ, nsmul_eq_mul, card_site, mul_comm (6 * Real.sqrt _), mul_assoc] at h₁
  exact (le_inv_mul_iff₀ hs).mpr ((mul_le_mul_iff_right₀ hc).mp h₁)

theorem u_response (n : ℕ) (d : ℝ) (a c : ℂ) :
    ⟪u n, Finite.embed (a • value n d kinetic - c • (1 : Repeat.State))⟫_ℂ =
      -a * ((d^2 * Real.sqrt (count n) : ℝ) : ℂ) := by
  have hc := count_pos n
  have hs : 0 < 6 * Real.sqrt (count n) := by positivity
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')
  rw [u_common n _ _ (fun x => probe_shift x d a c)]
  have he := congrArg Complex.ofReal (Real.sq_sqrt hc.le)
  push_cast at he ⊢
  linear_combination 6 * a * (d:ℂ)^2 * he

#print axioms u
#print axioms u_inner
#print axioms u_probe
#print axioms u_norm
#print axioms u_common
#print axioms u_bound
#print axioms u_response

end ADM.Split.FlatPair.Kin
