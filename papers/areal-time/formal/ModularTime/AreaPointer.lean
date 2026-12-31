import ModularTime.AreaHeating
import ModularTime.AreaCharge

/-! Schedule-dependent normalization for a meter with momentum supported
in [-1,1]. The bounds hold separately at every value of the magnitude
of the momentum, pairing the two signs with equal weights. -/
noncomputable section
namespace ModularTime.Gowdy.Design.Charge
open Real Finset Cov
set_option maxHeartbeats 900000

theorem weak_exp {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) : sinh s ≤ exp 1 * s := by
  have h : sinh s = exp s * ((1-exp (-(2*s)))/2) := by
    rw [sinh_eq,mul_div_assoc',mul_sub,mul_one,← Real.exp_add,show s + -(2*s) = -s by ring]
  rw [h]
  exact (mul_le_mul_of_nonneg_left
    (by linarith only [Real.add_one_le_exp (-(2*s))] : (1-exp (-(2*s)))/2 ≤ s)
    (exp_pos _).le).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) hs)

theorem weak_sq {s : ℝ} (hs : |s| ≤ 1) :
    sinh s ^ 2 ≤ exp 1 ^ 2 * s^2 := by
  have h := pow_le_pow_left₀ (sinh_nonneg_iff.mpr (abs_nonneg _)) (weak_exp (abs_nonneg _) hs) 2
  rw [mul_pow,sq_abs] at h
  rcases le_total 0 s with k | k
  · simpa only [abs_of_nonneg k] using h
  · simpa only [abs_of_nonpos k,sinh_neg,neg_sq] using h

variable {ι : Type*} [Fintype ι] {B C t p : ℝ} {j a L : ι → ℝ}

def mass (B : ℝ) (j a : ι → ℝ) := ∑ i, (1+j i/B)*(a i)^2

theorem normalizer (hc : 1 ≤ C) (hm : 0 < mass B j a) :
    ∃ t > 0, t^2 * C * mass B j a = 1 := by
  have h : 0 < C * mass B j a := mul_pos (by linarith) hm
  refine ⟨(√(C*mass B j a))⁻¹, by positivity,?_⟩
  rw [inv_pow,Real.sq_sqrt h.le,mul_assoc,inv_mul_cancel₀ h.ne']

theorem safe (hb : 0 < B) (hc : 1 ≤ C) (hj : ∀ i, 0 < j i)
    (ht : t^2 * C * mass B j a = 1) (hp : |p| ≤ 1)
    (hL : ∀ i, 0 ≤ L i) (hC : ∀ i, exp 1 ^ 2 * L i ≤ C) :
    ∑ i, j i * sinh (t*a i*p) ^ 2 * L i ≤ B := by
  have cp : 0 ≤ C := by linarith
  have hm (i : ι) : (a i)^2 ≤ mass B j a := by
    have h₁ : (a i)^2 ≤ (1+j i/B)*(a i)^2 := by
      rw [add_mul,one_mul]
      exact le_add_of_nonneg_right (mul_nonneg (div_pos (hj i) hb).le (sq_nonneg _))
    exact h₁.trans (single_le_sum (f:=fun i => (1+j i/B)*(a i)^2)
      (fun k _ => by have := hj k; positivity) (mem_univ i))
  have hsq (i : ι) : (t*a i*p)^2 ≤ t^2*(a i)^2 := by
    rw [mul_pow,mul_pow]
    exact mul_le_of_le_one_right (by positivity) (by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg p) hp 2)
  have hs (i : ι) : |t*a i*p| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs,one_pow,← ht]
    exact (hsq i).trans (mul_le_mul (le_mul_of_one_le_right (sq_nonneg _) hc)
      (hm i) (sq_nonneg _) (by positivity))
  calc
    _ ≤ ∑ i, B * (t^2 * C) * ((1+j i/B)*(a i)^2) := by
      apply sum_le_sum
      intro i _
      have h₁ := (weak_sq (hs i)).trans
        (mul_le_mul_of_nonneg_left (hsq i) (sq_nonneg _))
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (hj i).le) (hL i)
      have h₃ := mul_le_mul_of_nonneg_left (hC i)
        (mul_nonneg (hj i).le (mul_nonneg (sq_nonneg t) (sq_nonneg (a i))))
      rw [show B * (t^2 * C) * ((1+j i/B)*(a i)^2) =
        (B+j i)*t^2*(a i)^2*C by field_simp]
      linarith only [h₂,h₃,show 0 ≤ B*t^2*(a i)^2*C by positivity]
    _ = B := by rw [← mul_sum, mul_assoc, ← mass,ht,mul_one]

/-- A binomial number of selections per copy. Its contribution after
combining duplicate addresses is bounded without rounding the optimum. -/
theorem repeats {m n k : ℝ} (hm : 0 < m) (hn : n ∈ Set.Icc 0 m)
    (hk : k ≤ n/m + (n/m)^2) : m*k ≤ 2*n := by
  apply le_trans (mul_le_mul_of_nonneg_left hk hm.le)
  rw [mul_add,mul_div_cancel₀ _ hm.ne',div_pow,sq m,← mul_div_assoc,
    mul_div_mul_left _ _ hm.ne']
  have ht : n^2/m ≤ n := (div_le_iff₀ hm).mpr (by
    rw [sq]; exact mul_le_mul_of_nonneg_left hn.2 hn.1)
  linarith only [ht]

theorem noise {h d u n k : ι → ℝ} {m T : ℝ}
    (hh : ∀ i, 0 < h i) (hd : ∀ i, 0 ≤ d i)
    (hn : n ∈ feasible m T) (hk : ∀ i, k i ≤ 2*n i) :
    (∑ i, k i*h i*(q h d u n i)^2) ≤ 2*signal h d u n := by
  have hp : 0 ≤ penalty h d u n := sum_nonneg (fun i _ => mul_nonneg (hd i) (sq_nonneg _))
  rw [← identity hh hd hn u,mul_add,mul_sum]
  apply le_add_of_nonneg_of_le (by positivity)
  apply sum_le_sum
  intro i _
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hk i) (hh i).le) (sq_nonneg _)

end ModularTime.Gowdy.Design.Charge
