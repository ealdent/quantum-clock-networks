import SliceBranchDecodeBase

/-! # One tolerance for identifying the branch, scale time and proper time -/
noncomputable section
namespace ADM.Slice.Branch
open Filter Set Quantum
open Quantum.Motion (Launch precision precision_pos)
open Quantum.Motion.Readout (pointer speed_pos decode decode_bound decode_spec pointer_cont)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {s c a p p₁ p₂ T ε T₁ T₂ ε₁ ε₂ η t raw : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}


/-- The known offset can have either sign. Two units of error come from
undoing the gain, and the nearest-indication bound costs a further factor two. -/
theorem branchScale_bound (q : Launch u a j p T ε γ) (ha : 0 < a)
    (ht : |t| ≤ T) (r raw : ℝ) :
    Motion.Readout.speed u a j p * |branchScale q (2*raw-r) - t| ≤
      4 * |raw - (r/2 + pointer u a γ j t/2)| := by
  have hb := decode_bound q.segment ha q.clock q.segment.margin ht (2*raw-r)
  rw [show 2*raw-r - pointer u a γ j t = 2*(raw - (r/2 + pointer u a γ j t/2)) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  unfold branchScale
  linarith only [hb]

private theorem branchScale_error (q : Launch u a j p T ε γ) (ha : 0 < a)
    (ht : |t| ≤ T) {r : ℝ}
    (h : |raw - (r/2 + pointer u a γ j t/2)| < Motion.Readout.speed u a j p * precision c η /4) :
    |branchScale q (2*raw-r) - t| < precision c η := by
  apply lt_of_mul_lt_mul_left _ (speed_pos ha q.clock).le
  linarith only [branchScale_bound q ha ht r raw,h]

private theorem elapsed_error (q : Launch u a j p T ε γ) (b : Gauge u) {r : ℝ}
    (ht : |t| ≤ T) (hr : |r| ≤ T) (he : |r-t| < precision c η) :
    |Proper.τ b γ r - Proper.τ b γ t| < η := by
  have hb := (lt_div_iff₀ (by norm_num : (0:ℝ) < 524/125)).mp (lt_min_iff.mp he).2
  rw [mul_comm _ (524/125:ℝ)] at hb
  exact lt_of_mul_lt_mul_left ((q.calibration b b ht hr).trans_lt hb) (abs_nonneg c)

/-- The same raw radius works on both full calibration intervals. Each
gauge gives the same proper-time report, computed without a gauge input. -/
theorem calibrate (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
    (w : Window u a) {η : ℝ} (hη : 0 < η) :
    ∃ α : ℝ, 0 < α ∧
      (∀ t raw : ℝ, |t| ≤ T₁ → |raw - (1/2 + pointer u a γ₁ j t/2)| < α →
        first raw = true ∧ |scale q₁ q₂ raw - t| < η ∧
          ∀ b : Gauge u, |properTime q₁ q₂ raw - Proper.τ b γ₁ t| < η) ∧
      (∀ t raw : ℝ, |t| ≤ T₂ → |raw - (-1/2 + pointer u a γ₂ j t/2)| < α →
        first raw = false ∧ |scale q₁ q₂ raw - t| < η ∧
          ∀ b : Gauge u, |properTime q₁ q₂ raw - Proper.τ b γ₂ t| < η) := by
  refine ⟨min (3/8) (min (Motion.Readout.speed u a j p₁ * precision c η /4)
    (Motion.Readout.speed u a j p₂ * precision c η /4)),?_,?_,?_⟩
  · have hs₁ := speed_pos w.pos q₁.clock
    have hs₂ := speed_pos w.pos q₂.clock
    have hP := precision_pos u.branch hη
    positivity
  · intro t raw ht h
    obtain ⟨hsep,hw⟩ := lt_min_iff.mp h
    have hr : 0 ≤ raw := by
      linarith only [(abs_le.mp (pointer_bound q₁ w ht)).1,(abs_lt.mp hsep).1]
    have he : |scale q₁ q₂ raw - t| < precision c η := by
      rw [scale,if_pos hr]
      exact branchScale_error q₁ w.pos ht (r := 1) (lt_min_iff.mp hw).1
    obtain ⟨hi,heq⟩ := report_first q₁ q₂ hr
    refine ⟨(first_iff raw).mpr hr,(lt_min_iff.mp he).1,fun b => ?_⟩
    rw [heq b]
    exact elapsed_error q₁ b ht hi he
  · intro t raw ht h
    obtain ⟨hsep,hw⟩ := lt_min_iff.mp h
    have hr : raw < 0 := by
      linarith only [(abs_le.mp (pointer_bound q₂ w ht)).2,(abs_lt.mp hsep).2]
    have he : |scale q₁ q₂ raw - t| < precision c η := by
      rw [scale,if_neg hr.not_ge]
      simpa only [sub_neg_eq_add] using
        branchScale_error q₂ w.pos ht (r := -1) (lt_min_iff.mp hw).2
    obtain ⟨hi,heq⟩ := report_second q₁ q₂ hr
    refine ⟨(second_iff raw).mpr hr,(lt_min_iff.mp he).1,fun b => ?_⟩
    rw [heq b]
    exact elapsed_error q₂ b ht hi he

#print axioms branchScale_bound
#print axioms calibrate
end ADM.Slice.Branch
