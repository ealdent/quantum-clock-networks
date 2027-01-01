import SliceWeylProbeBase

/-! # Exact compact support of products of Fourier probe coefficients -/

noncomputable section
namespace ADM.Slice.Tidal.Smear
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open AddCircle
variable {δ ε : ℝ}
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

namespace Profile
variable (p : Profile δ) (q : Profile ε)

private theorem reflected_coeff (x : CircleT) (n : ℤ) :
    (∫ z : CircleT, fourier n z * q.spatial (x-z) ∂μ) = fourier n x * q.a n := by
  have h := q.recover (-n)
  rw [neg_neg,q.even] at h
  let f (z : CircleT) := fourier n z * q.spatial (x-z)
  change (∫ z, f z ∂μ) = _
  rw [← integral_add_right_eq_self (μ:=μ) f x,← h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have e : fourier n (z+x) = fourier n z * fourier n x := by
    simp only [fourier_apply,smul_add,toCircle_add,Circle.coe_mul]
  unfold f
  rw [e,show x-(z+x) = -z by abel,q.spatial_even]
  ring

theorem product_sum (x : CircleT) :
    HasSum (fun n : ℤ => ((p.a n * q.a n:ℝ):ℂ) * fourier n x)
      (∫ z : CircleT, p.spatial z * q.spatial (x-z) ∂μ) := by
  refine (p.pairing_sum (fun z => q.spatial (x-z))
    (q.spatial_continuous.comp (continuous_const.sub continuous_id))).congr_fun fun n => ?_
  rw [q.reflected_coeff,Complex.ofReal_mul]
  ring

private theorem product_vanish (x : ℝ) (hx : δ + ε < |Real.sin (x/2)|) :
    ∑' n : ℤ, ((p.a n * q.a n : ℝ):ℂ) * phase (n*x) = 0 := by
  have h := (p.product_sum q (x:CircleT)).tsum_eq
  simp only [fourier_real] at h
  rw [h,← integral_zero CircleT ℂ (μ:=μ)]
  apply integral_congr_ae
  filter_upwards with z
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective z
  by_cases hy : δ < |Real.sin (y/2)|
  · rw [p.spatial_support hy,zero_mul]
  have hh : |Real.sin (x/2)| ≤ |Real.sin (y/2)| + |Real.sin ((x-y)/2)| := by
    conv_lhs => rw [show x/2 = y/2 + (x-y)/2 by ring,Real.sin_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have he : ε < |Real.sin ((x-y)/2)| := by linarith
  rw [← AddCircle.coe_sub,q.spatial_support he,mul_zero]

private theorem product_summable {a : ℤ → ℝ} (ha : Summable a) (hp : ∀ n, 0 ≤ a n) :
    Summable (fun n => a n * q.a n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hp _) (q.nonneg n))
    (fun n => mul_le_mul_of_nonneg_left ?_ (hp n)) (ha.mul_right (∑' n, q.a n))
  exact q.summable.le_tsum n (fun i _ => q.nonneg i)

/-- Normalized Haar convolution. No upper bound on the sum of the radii is needed. -/
def combine : Profile (δ+ε) where
  a n := p.a n * q.a n
  nonneg n := mul_nonneg (p.nonneg n) (q.nonneg n)
  zero := by rw [p.zero,q.zero,mul_one]
  one := mul_pos p.one q.one
  even n := by rw [p.even,q.even]
  summable := q.product_summable p.summable p.nonneg
  fourth := by
    simp only [← mul_assoc]
    exact q.product_summable p.fourth (fun n => mul_nonneg (by positivity) (p.nonneg n))
  vanish := p.product_vanish q

@[simp] theorem combine_a (n : ℤ) : (p.combine q).a n = p.a n * q.a n := rfl

theorem combine_spatial (x : CircleT) :
    (p.combine q).spatial x = ∫ z : CircleT, p.spatial z * q.spatial (x-z) ∂μ :=
  (p.product_sum q x).tsum_eq

theorem combine_probe (x : CircleT) :
    (p.combine q).probe x = ∫ z : CircleT, p.probe z * q.probe (x-z) ∂μ := by
  apply Complex.ofReal_injective
  simp only [probe_eq,combine_spatial,← integral_complex_ofReal,Complex.ofReal_mul]

theorem combine_nonnegative (hp : ∀ x, 0 ≤ p.probe x) (hq : ∀ x, 0 ≤ q.probe x)
    (x : CircleT) : 0 ≤ (p.combine q).probe x := by
  rw [combine_probe]
  exact integral_nonneg fun z => mul_nonneg (hp _) (hq _)

#print axioms combine
#print axioms combine_probe
#print axioms combine_nonnegative
end Profile
end ADM.Slice.Tidal.Smear
