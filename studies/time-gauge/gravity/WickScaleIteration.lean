import WickScaleSample

/-!
A concrete contraction decoder on the calibrated interval. The convergence
estimate tolerates deterministic error in the projected signal. It assumes
the reference branch is already correct.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Flow Flow.DeSitter Flow.DeSitter.Torus
open Filter Set Wick
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
variable {c d s t u v : ℝ} {f p : ℝ → ℂ}

namespace Protocol
variable {g : Triad} (P : Protocol g) (e : Catalog)

private def clip (L y : ℝ) : ℝ := max (-L) (min L y)

private theorem clip_inside {L : ℝ} (h : 0 ≤ L) (y : ℝ) : |clip L y| ≤ L := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_bound {x L : ℝ} (hx : |x| ≤ L) (y : ℝ) :
    |clip L y - x| ≤ |y-x| := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  unfold clip
  rcases le_total L y with h|h
  · rw [min_eq_left h,max_eq_right (hl.trans hu),
      abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg (sub_nonneg.mpr (hu.trans h))]
    linarith
  rw [min_eq_right h]
  rcases le_total y (-L) with h'|h'
  · rw [max_eq_left h',abs_of_nonpos (sub_nonpos.mpr hl),
      abs_of_nonpos (sub_nonpos.mpr (h'.trans hl))]
    linarith
  rw [max_eq_right h']

/-- Iterate using two known reference responses and the measured scalar b.
The sign of R chooses one reference for the entire iteration. -/
def solve (R b : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 =>
    let x := solve R b n
    clip (P.cutoff e) (x + b - P.prediction e R x)

theorem solve_inside (R b : ℝ) (n : ℕ) : |P.solve e R b n| ≤ P.cutoff e := by
  cases n with
  | zero => rw [solve,abs_zero]; exact (P.cutoff_pos e).le
  | succ n => rw [solve]; exact clip_inside (P.cutoff_pos e).le _

theorem solve_bound {x : ℝ} (hx : |x| ≤ P.cutoff e) (R b : ℝ) (n : ℕ) :
    |P.solve e R b n - x| ≤ (1/2:ℝ)^n * P.cutoff e + 2 * |b-P.prediction e R x| := by
  induction n with
  | zero =>
    rw [solve,zero_sub,abs_neg,pow_zero,one_mul]
    exact hx.trans (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    let y := P.solve e R b n
    let F := P.prediction e R
    have hu : |F y - F x - (y-x)| ≤ |y-x| / 2 :=
      projected_remainder _ _ _ (P.detects (standard R) (standard_ne R))
        ((P.solve_inside e R b n).trans (P.cutoff_le e R)) (hx.trans (P.cutoff_le e R))
    rw [solve,pow_succ]
    apply (clip_bound hx _).trans
    change |y + b - F y - x| ≤ _ + 2 * |b-F x|
    rw [show y+b-F y-x = (b-F x) - (F y-F x-(y-x)) by ring]
    apply (abs_sub _ _).trans
    change |y-x| ≤ _ + 2 * |b - F x| at ih
    linarith

theorem solve_exact {x : ℝ} (hx : |x| ≤ P.cutoff e) (R : ℝ) :
    Tendsto (P.solve e R (P.prediction e R x)) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).mul_const (P.cutoff e)
  rw [zero_mul] at ht
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro n
  rw [Real.dist_eq]
  simpa only [sub_self,abs_zero,mul_zero,add_zero] using
    P.solve_bound e hx R (P.prediction e R x) n

/-- This limit concerns scalar computation using the known calibration.
It requires no new ensemble or vanishing experimental coupling. -/
def inverse (R b : ℝ) : ℝ := limUnder atTop (P.solve e R b)

theorem inverse_exact {x : ℝ} (hx : |x| ≤ P.cutoff e) (R : ℝ) :
    P.inverse e R (P.prediction e R x) = x := (P.solve_exact e hx R).limUnder_eq

end Protocol
#print axioms Protocol.solve_bound
#print axioms Protocol.inverse_exact
end ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
