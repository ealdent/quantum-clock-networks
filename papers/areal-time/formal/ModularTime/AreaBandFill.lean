import ModularTime.AreaBandPrice

/-! The fifth harmonic replaces missing occupation without a large phase error.
The bound is uniform for all fixed neighborhoods and sector prices in range. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Spectral
open Real Set MeasureTheory Marks
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def fill (η d : ℝ) := √(η*max (d/5-η) 0)/2

variable {η d e p k r : ℝ}

theorem fill_price (hη : 0 < η) (d : ℝ) :
    5*price η (fill η d)=max d (5*η) := by
  have hs : (fill η d)^2=η*max (d/5-η) 0/4 := by
    unfold fill
    rw [div_pow,sq_sqrt (by positivity)]
    norm_num
  unfold price
  rw [hs]
  field_simp
  rcases le_total d (5*η) with hd|hd
  · rw [max_eq_right hd,max_eq_right (by linarith only [hd] : (d-5*η)/5 ≤ 0)]
    ring
  rw [max_eq_left hd,max_eq_left (by linarith only [hd] : 0 ≤ (d-5*η)/5)]
  ring

theorem filled_interval (hη : 0 < η) (hp : p ≤ e) :
    p+5*price η (fill η (e-p)) ∈ Icc e (e+5*η) := by
  rw [fill_price hη]
  refine ⟨by linarith only [le_max_left (e-p) (5*η)],?_⟩
  rcases le_total (e-p) (5*η) with h|h
  · rw [max_eq_right h]; linarith
  rw [max_eq_left h]; linarith

theorem fill_le (hη : 0 < η) (hd : d ≤ e) (he : 0 ≤ e) :
    |fill η d| ≤ √(η*e/5)/2 := by
  unfold fill
  rw [abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sqrt_le_sqrt
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by positivity)) hη.le

theorem fill_phase (hη : 0 < η) (hd : d ≤ e) (he : 0 ≤ e) (hk : |k| ≤ r) :
    ‖1-rotate (k*fill η d)‖ ≤ r*(√(η*e/5)/2) := by
  refine (rotate_difference _).trans ?_
  rw [abs_mul]
  exact mul_le_mul hk (fill_le hη hd he) (abs_nonneg _) ((abs_nonneg _).trans hk)

end ModularTime.Gowdy.HistoryReader.Spectral
