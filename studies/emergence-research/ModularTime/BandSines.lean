import ModularTime.BandFunctional

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology

open scoped InnerProductSpace ComplexConjugate
open SpectrumTest CompactlySupported CompactlySupportedContinuousMap

namespace Band
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]


def cosine (s : ℝ) : TestFn := ⟨fun x => cos (x.val*s),by fun_prop⟩
def sine (s : ℝ) : TestFn := ⟨fun x => sin (x.val*s),by fun_prop⟩

theorem phase_error (x : ↥Range) {s t : ℝ} (u : |t-s| ≤ 1) :
    |cos (x.val*t)-cos (x.val*s)-(t-s)*(-(x.val*sin (x.val*s)))| ≤ |t-s|^2 ∧
    |sin (x.val*t)-sin (x.val*s)-(t-s)*(x.val*cos (x.val*s))| ≤ |t-s|^2 := by
  have k := remainder x.property u 1
  simp only [norm_one,mul_one] at k
  have a := (Complex.abs_re_le_norm _).trans k
  have b := (Complex.abs_im_le_norm _).trans k
  simp only [Complex.sub_re,Complex.sub_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    Complex.I_mul_re,Complex.I_mul_im,phase,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,mul_comm t x.val,mul_comm s x.val] at a b
  exact ⟨a,b⟩

theorem test_deriv {f : ℝ → TestFn} {d : TestFn} {s : ℝ}
    (e : ∀ t, |t-s| ≤ 1 → ∀ x : ↥Range,
      |f t x - f s x - (t-s)*d x| ≤ |t-s|^2) : HasDerivAt f d s := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_abs_sub_lt s (show (0:ℝ) < 1 by norm_num),
    eventually_abs_sub_lt s hc] with t b a
  rw [Real.norm_eq_abs]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [ContinuousMap.sub_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,
    Real.norm_eq_abs]
  exact (e t b.le x).trans (by rw [sq]; exact mul_le_mul_of_nonneg_right a.le (abs_nonneg _))

theorem cosine_deriv (s : ℝ) : HasDerivAt cosine (-(line*sine s)) s :=
  test_deriv fun _ b x => (phase_error x b).1

theorem sine_deriv (s : ℝ) : HasDerivAt sine (line*cosine s) s :=
  test_deriv fun _ b x => (phase_error x b).2

theorem cosine_zero : cosine 0 = 1 := by
  ext x
  change cos (x.val*0) = 1
  rw [mul_zero,cos_zero]

theorem sine_zero : sine 0 = 0 := by
  ext x
  change sin (x.val*0) = 0
  rw [mul_zero,sin_zero]

end Band
end ModularTime.Alarm

