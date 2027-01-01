import SliceWeylRecoilBase

/-! # Uniform second moment of the normalized excess kernel -/
noncomputable section
namespace ADM.Slice.Tidal.Recoil
open Filter MeasureTheory Set WaveSharp AddCircle
open scoped Real Topology ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
variable {δ : ℝ}

theorem cos_sum (p : Smear.Profile δ) (x : ℝ) :
    HasSum (fun n : ℤ => p.a n * Real.cos (n*x)) (p.probe (x:CircleT)) := by
  refine (Complex.hasSum_re (p.spatial_sum (x:CircleT))).congr_fun fun n => ?_
  rw [fourier_real,phase,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

private theorem scaled_le (p : Smear.Profile δ) (n : ℤ) :
    excess n * p.a n / excess 0 ≤ (2 / excess 0) * p.a n := by
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (excess_le_two n) (p.nonneg n)) (excess_pos 0).le

/-- Reuse the absolutely convergent probe calculus. Radius one imposes
no support restriction on the normalized excess. -/
def normalized (p : Smear.Profile δ) : Smear.Profile 1 where
  a n := excess n * p.a n / excess 0
  nonneg n := div_nonneg (mul_nonneg (excess_pos n).le (p.nonneg n)) (excess_pos 0).le
  zero := by rw [p.zero,mul_one,div_self (excess_pos 0).ne']
  one := div_pos (mul_pos (excess_pos _) p.one) (excess_pos _)
  even n := by rw [excess_neg,p.even]
  summable := Summable.of_nonneg_of_le
    (fun n => div_nonneg (mul_nonneg (excess_pos n).le (p.nonneg n)) (excess_pos 0).le)
    (scaled_le p) (p.summable.mul_left (2 / excess 0))
  fourth := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity)
      (div_nonneg (mul_nonneg (excess_pos n).le (p.nonneg n)) (excess_pos 0).le))
      (fun n => ?_) (p.fourth.mul_left (2 / excess 0))
    rw [mul_left_comm (2 / excess 0)]
    exact mul_le_mul_of_nonneg_left (scaled_le p n) (by positivity)
  vanish x hx := False.elim (hx.not_ge (Real.abs_sin_le_one _))

theorem excess_sum (p : Smear.Profile δ) (x : ℝ) :
    HasSum (fun n : ℤ => excess n * p.a n * Real.cos (n*x))
      (excess 0 * (normalized p).probe (x:CircleT)) := by
  refine ((cos_sum (normalized p) x).mul_left (excess 0)).congr_fun fun n => ?_
  symm
  change excess 0 * (excess n * p.a n / excess 0 * _) = _
  rw [← mul_assoc,mul_div_cancel₀ _ (excess_pos 0).ne']

theorem full_sum (p : Smear.Profile δ) {x : ℝ} (hx : δ < |Real.sin (x/2)|) :
    HasSum (fun n : ℤ =>
      (|(n:ℝ)| + 2) / Real.sqrt ((n:ℝ)^2 + 2) * p.a n * Real.cos (n*x))
      (excess 0 * (normalized p).probe (x:CircleT)) := by
  have e := (excess_sum p x).add (cos_sum p x)
  rw [p.probe_support hx,add_zero] at e
  refine e.congr_fun fun n => ?_
  simp only [excess]
  ring

/-- A single spectral majorant works for every input profile. -/
def cap : ℝ := 1 + ∑' n : ℤ, (excess n / excess 0)^2

theorem cap_one : 1 ≤ cap := le_add_of_nonneg_right (tsum_nonneg fun _ => sq_nonneg _)

theorem second_moment (p : Smear.Profile δ) (hp : ∀ n, p.a n ≤ 1) :
    (∫ z : CircleT, (normalized p).probe z ^ 2 ∂μ) ≤ cap := by
  let q := normalized p
  have h := (le_abs_self _).trans ((q.combine q).probe_le 0)
  rw [q.combine_probe] at h
  simp only [zero_sub,q.probe_even,← sq] at h
  have hsum : Summable (fun n : ℤ => (excess n / excess 0)^2) := by
    simp only [div_pow]
    exact excess_summable_sq.div_const _
  refine h.trans ((Summable.tsum_le_tsum (fun n => ?_) (q.combine q).summable hsum).trans
    (le_add_of_nonneg_left zero_le_one))
  rw [Smear.Profile.combine_a,← sq]
  refine pow_le_pow_left₀ (q.nonneg _) ?_ 2
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (excess_pos _).le (hp _)) (excess_pos 0).le

#print axioms excess_sum
#print axioms full_sum
#print axioms second_moment

end ADM.Slice.Tidal.Recoil
