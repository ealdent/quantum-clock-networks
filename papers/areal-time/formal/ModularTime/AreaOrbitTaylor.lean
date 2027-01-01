import ModularTime.AreaOrbitPrior

/-! An interval of frequency displacements is covered by just one
covariance. The statement tests it against arbitrary complex weights.
The column estimates run over every Taylor order. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Finset
set_option maxHeartbeats 410000
variable {ι : Type*} {s : Finset ι} {w x : ι → ℂ} {b v a : ℝ}

theorem cover_exp (h : ∀ r : ℕ, ‖∑ j ∈ s, w j*(x j)^r‖ ≤ a*b^r) (z : ℂ) :
    ‖∑ j ∈ s, w j*Complex.exp (z*x j)‖ ≤ a*exp (b*‖z‖) := by
  rw [Complex.exp_eq_exp_ℂ,exp_eq_exp_ℝ]
  have hi (j : ι) (_ : j ∈ s) :
      HasSum (fun r : ℕ => w j*((z*x j)^r/(r.factorial:ℂ)))
        (w j*NormedSpace.exp ℂ (z*x j)) :=
    (NormedSpace.expSeries_div_hasSum_exp ℂ (z*x j)).mul_left (w j)
  have hs := hasSum_sum hi
  apply hs.norm_le_of_bounded ((NormedSpace.expSeries_div_hasSum_exp ℝ (b*‖z‖)).mul_left a)
  intro r
  have he : (∑ j ∈ s, w j*((z*x j)^r/r.factorial)) =
      (∑ j ∈ s, w j*x j^r)*(z^r/r.factorial) := by
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by rw [mul_pow];ring
  rw [he,norm_mul,norm_div,norm_pow,Complex.norm_natCast,mul_pow b]
  exact (mul_le_mul_of_nonneg_right (h r) (show 0 ≤ ‖z‖^r/r.factorial by positivity)).trans_eq
    (by ring)

theorem cover_block {u : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (h : ∀ r : ℕ, u * ((1:ℝ)/2)^r * ‖∑ j ∈ s, w j*x j^r‖^2 ≤ v) (z : ℂ) :
    ‖∑ j ∈ s, w j*Complex.exp (z*x j)‖ ≤ √(v/u)*exp (√2*‖z‖) := by
  apply cover_exp
  intro r
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),← pow_mul,mul_comm r,pow_mul,sq_sqrt (by norm_num)]
  have h' := h r
  rw [div_pow,one_pow,mul_one_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h'
  rw [div_mul_eq_mul_div,le_div_iff₀ hu,mul_comm _ u]
  exact h'

end ModularTime.Gowdy.Typical
