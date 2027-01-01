import ModularTime.AreaReadSpectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Unnormalized Fejér density for n equally likely candidates. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Read
open Real MeasureTheory Set Finset
set_option maxHeartbeats 1250000

def fejer (n : ℕ) (t : ℝ) := ‖∑ j ∈ range n, rotate t ^ j‖^2

theorem fejer_cont (n : ℕ) : Continuous (fejer n) := by
  unfold fejer rotate
  fun_prop

theorem fejer_bound (n : ℕ) (t : ℝ) :
    fejer n t ∈ Icc (0:ℝ) ((n:ℝ)^2) := by
  refine ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) ?_ _⟩
  apply (norm_sum_le _ _).trans
  simp [norm_pow,rotate_norm]

theorem fejer_character (n : ℕ) (t : ℝ) :
    (↑(fejer n t) : ℂ) = ∑ j : Fin n, ∑ k : Fin n, harmonic (delta j k) t := by
  have h (j : ℕ) : rotate t ^ j = harmonic j t := by
    simp [Grid.rotate_nat,harmonic]
  unfold fejer
  rw [← Fin.sum_univ_eq_sum_range (fun j => rotate t ^ j),
    Complex.sq_norm,← Complex.mul_conj]
  simp only [h,map_sum,sum_mul,mul_sum,
    harmonic_conj,harmonic_add,delta,sub_eq_add_neg]
  exact sum_comm

theorem fejer_mass (n : ℕ) : (∫ t, fejer n t ∂circle) = n := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [fejer_character]
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ =>
    circle_int (harmonic_cont _)))]
  have h (j : Fin n) : (∫ t, ∑ k : Fin n, harmonic (delta j k) t ∂circle) = 1 := by
    rw [integral_finset_sum _ (fun k _ => circle_int (harmonic_cont _))]
    simp [harmonic_mean,delta_zero]
  simp [h]

theorem rotate_period : Function.Periodic rotate (2*π) := by
  intro t
  rw [Grid.rotate_add,show 2*π=π+π by ring,Grid.rotate_add,Grid.rotate_pi]
  ring

theorem fejer_period (n : ℕ) : Function.Periodic (fejer n) (2*π) := by
  intro t
  simp only [fejer,rotate_period t]

theorem fejer_even (n : ℕ) (t : ℝ) : fejer n (-t) = fejer n t := by
  have h : rotate (-t) = starRingEnd ℂ (rotate t) := by
    simpa [harmonic] using (harmonic_conj 1 t).symm
  simp only [fejer,h,← map_pow,← map_sum,RCLike.norm_conj]

theorem fejer_identity (n : ℕ) (t : ℝ) :
    (1-cos t)*fejer n t = 1-cos (n*t) := by
  have hg (x : ℝ) : ‖rotate x-1‖^2 = 2*(1-cos x) := by
    have h := rotate_gap 1 1 x
    rw [Complex.ofReal_one,one_mul] at h
    rw [norm_sub_rev,h]
    ring
  have hs : fejer n t * (2*(1-cos t)) = 2*(1-cos (n*t)) := by
    rw [← hg,fejer,← mul_pow,← norm_mul,geom_sum_mul,Grid.rotate_nat,hg]
  linarith only [hs]

end ModularTime.Gowdy.HistoryReader.Read
