import ScaleTTWidthField

/-! # A single mistuned site gives a large opposite pair -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace LatticeChart
open LatticeCharge (Site)
open LatticeReduced (kineticCubic curvatureCubic dual)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 970000
open LatticeTT (freq)

/-- Squared coefficient in the quadratic lower bound for a mistuned pair. -/
def widthPairRate (r unit : ℝ) : ℝ := (unit^2 / Real.exp r / 5000)^2

theorem widthPairRate_pos (r : ℝ) {unit : ℝ} (hu : 0 < unit) : 0 < widthPairRate r unit := by
  unfold widthPairRate
  positivity

variable {S : Finset Site} {s c r : ℝ} (b : Frame)

/-- The last factor is greater than one, even for arbitrarily large or small widths. -/
theorem Frame.pair_drift_eq (r : ℝ) (i : Site) :
    b.pairAmplitude r i = -(b.hbar / Real.exp r) * b.widthDrift r i *
      (1 + Real.exp r ^ 2 * freq i.1.val / (2 * b.width i ^ 2)) := by
  have hw := b.pos i
  have ha := Real.exp_pos r
  rw [pairAmplitude,← LatticeTT.freq_sq,widthDrift,Real.exp_neg,two_mul r,Real.exp_add]
  field_simp
  ring

theorem Frame.pair_drift_lower (r : ℝ) (i : Site) :
    b.hbar / Real.exp r * |b.widthDrift r i| ≤ |b.pairAmplitude r i| := by
  have hp := div_pos b.hbar_pos (Real.exp_pos r)
  have hk := pair_freq_pos i
  have hw := b.pos i
  have hq : 0 < Real.exp r ^ 2 * freq i.1.val / (2 * b.width i ^ 2) := by positivity
  rw [b.pair_drift_eq,abs_mul,abs_mul,abs_neg,abs_of_pos hp,
    abs_of_pos (add_pos zero_lt_one hq)]
  exact le_mul_of_one_le_right (mul_nonneg hp.le (abs_nonneg _)) (le_add_of_nonneg_right hq.le)

/-- The actual normalized matrix element grows quadratically in squared norm
whenever this site's multiplier error is at least n/5000. -/
theorem width_pair_far (u : LatticeChart.Chart S s c)
    (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) {n : ℕ}
    (hf : (n:ℝ)/5000 ≤ |b.widthDrift r i.val|) :
    widthPairRate r b.unit * (n:ℝ)^2 ≤ ‖matrix b u r {(i,true),(i,false)} 0‖^2 := by
  have hu := b.positive
  rw [matrix_pair_eq b u h,Complex.norm_real,Real.norm_eq_abs,widthPairRate,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans ?_ (b.pair_drift_lower r i.val)
  rw [Frame.hbar,div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

#print axioms Frame.pair_drift_eq
#print axioms Frame.pair_drift_lower
#print axioms width_pair_far

end ADM.Quantum.ScaleTT
