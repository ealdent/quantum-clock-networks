import HJClock
import HJSampleLaw
import HJWidthRecovery

/-! # One sample of an infinite family of tensor positions

The product law is a choice of independence between positive sine
frequencies of one polarization. Each one-mode probability density
is proved to agree with the normalized Schrödinger wave.
-/
noncomputable section
namespace ADM.Quantum.HJ.Flow
open MeasureTheory ProbabilityTheory Filter Riccati
open scoped Topology Real NNReal ENNReal
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 240000

def frequency (n : ℕ) := (n:ℝ) + 1
theorem frequency_pos (n : ℕ) : 0 < frequency n := by unfold frequency; positivity

theorem frequency_top : Tendsto frequency atTop atTop :=
  tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) tendsto_natCast_atTop_atTop

def admissibleData (c : ℝ) (B : ℕ → ℂ) := ∀ n, 0 < c*(B n).im

def sigma (c t : ℝ) (B : ℕ → ℂ) (n : ℕ) :=
  Real.sqrt (variance (tensorWave c (frequency n) (B n) t))

def observations (c t : ℝ) (B : ℕ → ℂ) := Sample.law (sigma c t B)

instance observations_probability (c t : ℝ) (B : ℕ → ℂ) :
    IsProbabilityMeasure (observations c t B) := Sample.law_probability _

variable {c : ℝ} (t : ℝ) {B : ℕ → ℂ} (hc : c ≠ 0) (hd : admissibleData c B)

include hc hd

theorem sigma_square (n : ℕ) :
    (sigma c t B n)^2 = 1/(2*(width c (frequency n) (B n) t).im) := by
  have h := width_pos c _ _ hc (frequency_pos n) (hd n) t
  rw [sigma, (born c _ _ hc (frequency_pos n) (hd n) t).2.2.2, Real.sq_sqrt]
  positivity

theorem sigma_pos (n : ℕ) : 0 < sigma c t B n := by
  rw [sigma, (born c _ _ hc (frequency_pos n) (hd n) t).2.2.2]
  have h := width_pos c _ _ hc (frequency_pos n) (hd n) t
  positivity

theorem born_measure (n : ℕ) :
    (observations c t B).map (fun y => y n) =
    MeasureTheory.volume.withDensity (fun x : ℝ =>
      ENNReal.ofReal (‖tensorWave c (frequency n) (B n) t x‖^2)) := by
  have h := sigma_pos t hc hd n
  have hn : (⟨(sigma c t B n)^2, sq_nonneg _⟩:ℝ≥0) ≠ 0 :=
    NNReal.coe_ne_zero.mp (pow_ne_zero 2 h.ne')
  rw [observations, Sample.law_eval, gaussianReal_of_var_ne_zero _ hn]
  congr 1
  funext x
  rw [gaussianPDF, gaussianPDFReal, tensorWave, Gaussian.norm_sq]
  simp only [NNReal.coe_mk, sub_zero, sigma_square t hc hd n]
  have hb := width_pos c _ _ hc (frequency_pos n) (hd n) t
  generalize (width c (frequency n) (B n) t).im = b at *
  rw [← Real.sqrt_inv,
    show (2 * π * (1/(2*b)))⁻¹ = b / π by field_simp,
    show -(x^2) / (2 * (1 / (2*b))) = -b * x^2 by field_simp]

theorem power_limit {p : ℂ} (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hB : Tendsto B atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1) * sigma c t B n ^ 2) atTop
      (𝓝 (1 / size c t ^ 2)) := by
  simp only [sigma_square t hc hd]
  exact variance_leading (size_pos c t) hp hp' frequency_top hB

theorem recover_scale {p : ℂ} (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hB : Tendsto B atTop (𝓝 p)) :
    ∀ᵐ y ∂observations c t B, Sample.estimate y = 1 / size c t ^ 2 :=
  Sample.estimate_ae (power_limit t hc hd hp hp' hB)

#print axioms sigma_square
#print axioms sigma_pos
#print axioms born_measure
#print axioms power_limit
#print axioms recover_scale
end ADM.Quantum.HJ.Flow
