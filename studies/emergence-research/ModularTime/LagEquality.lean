import ModularTime.LagPayoff

noncomputable section
namespace ModularTime.SpectrumTest
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure ℝ} [IsFiniteMeasure μ]

namespace Device
variable (A : Device H)

def signal (t : ℝ) := (1+cos (π*t))/4

structure Ideal : Prop where
  half : A.p = 1/2
  gram : ∀ t, ⟪A.v,A.U t A.v⟫_ℂ = (signal t : ℂ)
  seed : ∀ t ∈ Icc (0:ℝ) 1, A.P (A.U t A.v) = (target t : ℂ) • A.v

variable {A}

theorem Spectral.bound (h : A.Spectral μ) (d : positive μ = 0 ∨ negative μ = 0) :
    score A.diff A.reward ≤ 4/27 := h.data.extreme_energy d

theorem Spectral.sides (h : A.Spectral μ) :
    max 0 ((mismatches A.diff - √(A.p * avg A.reward)/top)/2) ≤
      min (positive μ) (negative μ) := h.data.both

theorem Spectral.maximum (h : A.Spectral μ) : score A.diff A.reward ≤ 1/4 :=
  h.data.ceiling

theorem split_integral (e : ∀ᵐ x ∂μ, |x| = π)
    (a : positive μ = 1/8) (b : negative μ = 1/8) (f : ℝ → ℝ) :
    ∫ x, f x ∂μ = f π / 8 + f (-π) / 8 := by
  have q : (fun x => f x) =ᶠ[ae μ]
      (fun x => (Ioi (0:ℝ)).indicator (fun _ => f π) x +
        (Iio (0:ℝ)).indicator (fun _ => f (-π)) x) := by
    filter_upwards [e] with x h
    rcases le_total 0 x with g|g
    · rw [abs_of_nonneg g] at h
      simp [h,pi_pos,not_lt_of_ge pi_pos.le]
    rw [abs_of_nonpos g] at h
    have k : x = -π := by linarith
    simp [k,pi_pos,not_lt_of_ge pi_pos.le]
  unfold positive at a
  unfold negative at b
  rw [integral_congr_ae q,integral_add
    ((integrable_const _).indicator measurableSet_Ioi)
    ((integrable_const _).indicator measurableSet_Iio),
    integral_indicator_const _ measurableSet_Ioi,integral_indicator_const _ measurableSet_Iio,
    a,b,smul_eq_mul,smul_eq_mul]
  ring

theorem Spectral.ideal (h : A.Spectral μ) (s : score A.diff A.reward = 1/4) : A.Ideal := by
  obtain ⟨k,u,a,b,z⟩ := h.data.exact s
  refine ⟨k,fun t => ?_,fun t ht => ?_⟩
  · apply Complex.ext
    · rw [h.re,even,k,split_integral u a b,Complex.ofReal_re,signal,neg_mul,cos_neg]
      ring
    rw [h.im,odd,split_integral u a b,Complex.ofReal_im,neg_mul,sin_neg]
    ring
  have f := z t ht
  rw [A.reward_norm,sq_eq_zero_iff,norm_eq_zero,residual,sub_eq_zero] at f
  exact f

end Device

end ModularTime.SpectrumTest

