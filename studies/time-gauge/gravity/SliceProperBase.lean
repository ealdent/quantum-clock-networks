import TorusMotionLaunch
import SliceFiberEinstein

/-! # Calibration by normal proper time on homogeneous Einstein launches -/
noncomputable section
namespace ADM.Slice.Proper
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
open Quantum.Motion (Launch)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (proper)
open Quantum.TorusAtlas.Homogeneous.Einstein (clockValue durations)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1350000

variable {s c a p T ε t r : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

/-- Signed elapsed time from the marked slice along the homogeneous normal.
The integral uses unsigned lapse on either branch. -/
abbrev τ (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) := proper b γ

def slow (c : ℝ) : ℝ := (476/125) / |c|
def fast (c : ℝ) : ℝ := (524/125) / |c|

theorem rates (hc : c ≠ 0) : 0 < slow c ∧ slow c ≤ fast c := by
  unfold slow fast
  exact ⟨by positivity,div_le_div_of_nonneg_right (by norm_num) (abs_nonneg _)⟩

theorem fast_pos (hc : c ≠ 0) : 0 < fast c := (rates hc).1.trans_le (rates hc).2

@[simp] theorem zero (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) : τ b γ 0 = 0 :=
  intervalIntegral.integral_same

variable (q : Launch u a j p T ε γ) (b : Gauge u)
include q

theorem lapse_integral (b' : Gauge u) (ht : |t| ≤ T) (x : X) :
    τ b γ t = ∫ r in (0:ℝ)..t, Einstein.lapse b' γ r x :=
  q.clock.toTrajectory.proper_eq b b' x (q.inside ht)

theorem gauge_independent (b' : Gauge u) (ht : |t| ≤ T) : τ b γ t = τ b' γ t :=
  lapse_integral q b b' ht 0

theorem normal_time (ht : |t| ≤ T) (x : X) :
    HasDerivAt (τ b γ) (Einstein.lapse b γ t x) t ∧
    Einstein.ambient b γ (t,x) (1,0) (1,0) = -(deriv (τ b γ) t)^2 ∧
    clockValue u (γ t) x - clockValue u (γ 0) x = τ b γ t := by
  have h := q.clock.toTrajectory
  have hi := q.inside ht
  refine ⟨?_,h.proper_line b hi x,(q.geometry b ht x).2.2⟩
  have he : Einstein.lapse b γ t x = Einstein.lapse b γ t 0 := by
    unfold Einstein.lapse
    rw [((h.pure t hi).gauge (h.inside t hi) b).1,map_smul,map_smul,map_one,map_one]
  rw [he]
  exact h.proper_deriv b hi

theorem duration (hr : |r| ≤ T) (ht : |t| ≤ T) (hrt : r < t) :
    IsGreatest (durations b γ ε r t) (τ b γ t - τ b γ r) :=
  q.distance b hr ht hrt

theorem strict : StrictMonoOn (τ b γ) (Icc (-T) T) := by
  intro x hx y hy hxy
  exact q.clock.toTrajectory.proper_strict b (q.inside (abs_le.mpr hx))
    (q.inside (abs_le.mpr hy)) hxy

theorem continuous : ContinuousOn (τ b γ) (Icc (-T) T) :=
  fun _ ht => (normal_time q b (abs_le.mpr ht) 0).1.continuousAt.continuousWithinAt

theorem comparison (hr : |r| ≤ T) (ht : |t| ≤ T) :
    slow c * |t-r| ≤ |τ b γ t - τ b γ r| ∧
    |τ b γ t - τ b γ r| ≤ fast c * |t-r| := by
  wlog hrt : r ≤ t generalizing r t
  · rw [abs_sub_comm t r,abs_sub_comm (τ b γ t)]
    exact this ht hr (le_of_not_ge hrt)
  have hc := abs_pos.mpr u.branch
  have hm := (strict q b).monotoneOn (abs_le.mp hr) (abs_le.mp ht) hrt
  have h := q.clock.toTrajectory.proper_bounds b (q.inside hr) (q.inside ht) hrt
  rw [abs_of_nonneg (sub_nonneg.mpr hrt),abs_of_nonneg (sub_nonneg.mpr hm)]
  unfold slow fast
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ hc,mul_comm (τ b γ t - τ b γ r)]
    exact h.1
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm (τ b γ t - τ b γ r)]
  exact h.2

/-- The inverse exists throughout the entire closed proper-time interval. -/
theorem onto {l h : ℝ} (hl : -T ≤ l) (hh : h ≤ T) (hlh : l ≤ h) :
    Icc (τ b γ l) (τ b γ h) ⊆ τ b γ '' Icc l h :=
  intermediate_value_Icc hlh ((continuous q b).mono (Icc_subset_Icc hl hh))

#print axioms lapse_integral
#print axioms normal_time
#print axioms duration
#print axioms comparison
#print axioms onto
end ADM.Slice.Proper
