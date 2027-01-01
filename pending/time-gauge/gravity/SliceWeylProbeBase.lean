import SliceWeylSmear

/-! # Real, even, normalized Fourier synthesis for the tidal probe -/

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

variable (p : Profile δ)

def spatial (x : CircleT) : ℂ := ∑' n : ℤ, (p.a n : ℂ) * fourier n x

def probe (x : CircleT) : ℝ := (p.spatial x).re

theorem spatial_real (x : ℝ) :
    p.spatial (x:CircleT) = ∑' n : ℤ, (p.a n:ℂ) * phase (n*x) := by
  simp only [spatial,fourier_real]

theorem spatial_support {x : ℝ} (h : δ < |Real.sin (x/2)|) :
    p.spatial (x:CircleT) = 0 := (p.spatial_real x).trans (p.vanish x h)

private theorem term_norm (n : ℤ) (x : CircleT) :
    ‖(p.a n:ℂ) * fourier n x‖ = p.a n := by
  rw [norm_mul,show ‖fourier n x‖ = 1 from Circle.norm_coe _,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.nonneg n)]

theorem spatial_sum (x : CircleT) :
    HasSum (fun n : ℤ => (p.a n:ℂ) * fourier n x) (p.spatial x) :=
  (Summable.of_norm_bounded p.summable (fun n => (p.term_norm n x).le)).hasSum

theorem spatial_continuous : Continuous p.spatial :=
  continuous_tsum (fun n => continuous_const.mul (fourier n).continuous)
    p.summable fun n x => (p.term_norm n x).le

theorem spatial_conj (x : CircleT) : conj (p.spatial x) = p.spatial x := by
  have h := (Equiv.neg ℤ).hasSum_iff.mpr (p.spatial_sum x)
  refine (p.spatial_sum x).star.unique (h.congr_fun fun n => ?_)
  simp only [Function.comp_apply,Equiv.neg_apply,p.even,fourier_neg,
    Complex.star_def,map_mul,Complex.conj_ofReal]

theorem spatial_even (x : CircleT) : p.spatial (-x) = p.spatial x := by
  have h := (Equiv.neg ℤ).hasSum_iff.mpr (p.spatial_sum x)
  refine (p.spatial_sum (-x)).unique (h.congr_fun fun n => ?_)
  simp only [Function.comp_apply,Equiv.neg_apply,p.even,fourier_apply,
    smul_neg,neg_smul]

theorem probe_eq (x : CircleT) : (p.probe x:ℂ) = p.spatial x := by
  have h := Complex.conj_eq_iff_im.mp (p.spatial_conj x)
  simpa only [h,Complex.ofReal_zero,zero_mul,add_zero] using Complex.re_add_im (p.spatial x)

theorem probe_continuous : Continuous p.probe := Complex.continuous_re.comp p.spatial_continuous

theorem probe_even (x : CircleT) : p.probe (-x) = p.probe x := by
  rw [probe,probe,spatial_even]

theorem probe_support {x : ℝ} (h : δ < |Real.sin (x/2)|) :
    p.probe (x:CircleT) = 0 := by rw [probe,p.spatial_support h,Complex.zero_re]

/-- Pairing with any continuous multiplier can be computed term by term. -/
theorem pairing_sum (g : CircleT → ℂ) (hg : Continuous g) :
    HasSum (fun n => (p.a n:ℂ) * ∫ z : CircleT, fourier n z * g z ∂μ)
      (∫ z : CircleT, p.spatial z * g z ∂μ) := by
  let f (n : ℤ) (z : CircleT) := ((p.a n:ℂ) * fourier n z) * g z
  have hi (n : ℤ) : Integrable (f n) μ :=
    ((continuous_const.mul (fourier n).continuous).mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : Summable fun n => ∫ z, ‖f n z‖ ∂μ := by
    simp only [f,norm_mul,show ∀ z : CircleT, ∀ n, ‖fourier n z‖ = 1 from
      fun _ _ => Circle.norm_coe _,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (p.nonneg _),integral_const_mul]
    exact p.summable.mul_right _
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have he (z : CircleT) : ∑' n, f n z = p.spatial z * g z :=
    ((p.spatial_sum z).mul_right (g z)).tsum_eq
  simp only [he] at h
  exact h.congr_fun fun n => by simp only [f,mul_assoc,integral_const_mul]

theorem recover (n : ℤ) :
    (∫ z : CircleT, p.spatial z * fourier (-n) z ∂μ) = (p.a n:ℂ) := by
  have ho (k : ℤ) :
      (∫ z : CircleT, fourier k z * fourier (-n) z ∂μ) = if n = k then 1 else 0 := by
    simp only [fourier_neg]
    rw [← MeasureTheory.ContinuousMap.inner_toLp μ]
    exact orthonormal_iff_ite.mp (orthonormal_fourier (T:=2*π)) n k
  have h := (p.pairing_sum _ (fourier (-n)).continuous).tsum_eq.symm
  simp only [ho] at h
  rw [h,tsum_eq_single n]
  · simp
  · intro k hk
    rw [if_neg hk.symm,mul_zero]

theorem spatial_mean : (∫ z, p.spatial z ∂μ) = 1 := by
  simpa only [neg_zero,fourier_zero,mul_one,p.zero,Complex.ofReal_one] using p.recover 0

theorem probe_mean : (∫ z, p.probe z ∂μ) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_one]
  simp only [p.probe_eq,p.spatial_mean]

#print axioms spatial_conj
#print axioms probe_even
#print axioms recover
#print axioms probe_mean
end Profile
end ADM.Slice.Tidal.Smear
