import ModularTime.AreaBandOne
import ModularTime.AreaShiftFold

/-! Closest accessible input angle for a fixed spectral bound. The input can
use any lift. A short representative attains the bound without wrapping. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.PhaseNoise
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def retained (b t : ℝ) := cos (max (|t|-b) 0)
def clip (b t : ℝ) := max (t-b) 0 - max (-t-b) 0

theorem clip_cont (b : ℝ) : Continuous (clip b) := by unfold clip; fun_prop

theorem retained_cont (b : ℝ) : Continuous (retained b) := by unfold retained; fun_prop

theorem clip_odd (b t : ℝ) : clip b (-t) = -clip b t := by simp [clip]

theorem clip_pos {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    clip b t = max (t-b) 0 := by
  rw [clip,max_eq_right (show -t-b ≤ 0 by linarith),sub_zero]

theorem clip_abs {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    |clip b t| = max (|t|-b) 0 := by
  rcases le_total 0 t with h|h
  · rw [clip_pos hb h,abs_of_nonneg (le_max_right _ _),abs_of_nonneg h]
  have hn := neg_nonneg.mpr h
  rw [← abs_neg,← clip_odd,clip_pos hb hn,abs_of_nonneg (le_max_right _ _),
    abs_of_nonpos h]

theorem clip_attain {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    |t-clip b t| ≤ b ∧ cos (clip b t) = retained b t := by
  refine ⟨?_, by rw [← cos_abs,clip_abs hb,retained]⟩
  have hp {s : ℝ} (hs : 0 ≤ s) : |s-clip b s| ≤ b := by
    rw [clip_pos hb hs,abs_le]
    constructor
    · have h : max (s-b) 0 ≤ s := max_le (sub_le_self _ hb) hs
      linarith
    linarith [le_max_left (s-b) 0]
  rcases le_total 0 t with ht|ht
  · exact hp ht
  have hn := hp (neg_nonneg.mpr ht)
  rwa [clip_odd,neg_sub_neg,abs_sub_comm] at hn

theorem best_cos {t a b : ℝ} (ht : |t| ≤ π) (ha : |t-a| ≤ b) :
    cos a ≤ retained b t := by
  obtain ⟨c,hc,hl,hs⟩ := Shift.fold_angle ht a
  have hca : cos a ≤ cos c := by unfold Shift.chord at hl; linarith
  apply hca.trans
  rw [← cos_abs,retained]
  apply cos_le_cos_of_nonneg_of_le_pi (le_max_right _ _) (abs_le.mpr hc)
  apply max_le _ (abs_nonneg _)
  have hh : |t-c| ≤ |t-a| := by
    nlinarith only [sq_abs (t-c),sq_abs (t-a),hs,abs_nonneg (t-a)]
  have h : |t| ≤ |t-c| + |c| := by simpa using abs_add_le (t-c) c
  linarith

end ModularTime.Gowdy.HistoryReader.PhaseNoise
