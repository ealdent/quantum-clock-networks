import SliceProperBase

/-! # Endpoint-sensitive separation of proper-time reports -/
noncomputable section
namespace ADM.Slice.Proper
open Set Filter
open scoped Topology InnerProductSpace
open Quantum.Motion (Launch)
open Quantum.TorusAtlas (Atlas Gauge)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1350000

variable {s c a p T ε t r d e L B : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

/-- Proper duration of the actual interval on which confidence is required. -/
def spanTime (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (T : ℝ) : ℝ :=
  τ b γ (T/4) - τ b γ (-(T/4))

/-- Tolerance in the original parameter obtained by cutting off
the largest missing endpoint durations allowed by the upper lapse bound. -/
def endpointRadius (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (T d : ℝ) : ℝ :=
  T/4 - (spanTime b γ T - 2*d)/(2*fast c)

/-- Either the lower lapse bound or the endpoint argument suffices. -/
def coordinateRadius (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (T d : ℝ) : ℝ :=
  min (d/slow c) (endpointRadius b γ T d)

variable (q : Launch u a j p T ε γ) (b : Gauge u)
include q

theorem spanTime_independent (b' : Gauge u) :
    spanTime b γ T = spanTime b' γ T := by
  have ht : |T/4| ≤ T := by
    rw [abs_of_pos (by linarith [q.duration] : 0 < T/4)]
    linarith [q.duration]
  rw [spanTime,spanTime,gauge_independent q b b' ht,
    gauge_independent q b b' (show |-(T/4)| ≤ T by rwa [abs_neg])]

theorem spanTime_duration :
    IsGreatest (Quantum.TorusAtlas.Homogeneous.Einstein.durations b γ ε (-(T/4)) (T/4))
      (spanTime b γ T) := by
  have ht : |T/4| ≤ T := by
    rw [abs_of_pos (by linarith [q.duration] : 0 < T/4)]
    linarith [q.duration]
  exact duration q b (by rwa [abs_neg]) ht (by linarith [q.duration])

theorem spanTime_bounds :
    slow c*(T/2) ≤ spanTime b γ T ∧ spanTime b γ T ≤ fast c*(T/2) := by
  have ht : |T/4| ≤ T := by
    rw [abs_of_pos (by linarith [q.duration] : 0 < T/4)]
    linarith [q.duration]
  have hr : |-(T/4)| ≤ T := by rwa [abs_neg]
  have hle : -(T/4) ≤ T/4 := by linarith [q.duration]
  have hτ := (strict q b).monotoneOn (abs_le.mp hr) (abs_le.mp ht) hle
  have h := comparison q b hr ht
  rw [abs_of_nonneg (sub_nonneg.mpr hle),abs_of_nonneg (sub_nonneg.mpr hτ),
    show T/4 - -(T/4) = T/2 by ring] at h
  exact h

/-- At fixed lag, compare the omitted portions of the two ends
with the actual proper span. No linearity of the calibration is needed. -/
theorem endpoint_loss (hr : |r| ≤ T/4) (ht : |t| ≤ T/4) :
    spanTime b γ T - fast c*(T/2-|t-r|) ≤ |τ b γ t - τ b γ r| := by
  wlog hle : r ≤ t generalizing r t
  · rw [abs_sub_comm t r,abs_sub_comm (τ b γ t)]
    exact this ht hr (le_of_not_ge hle)
  have hT : T/4 ≤ T := by linarith [q.duration]
  have hh : |T/4| ≤ T := by
    rw [abs_of_pos (by linarith [q.duration] : 0 < T/4)]
    exact hT
  have hu := (le_abs_self _).trans (comparison q b (ht.trans hT) hh).2
  have hl := (le_abs_self _).trans
    (comparison q b (show |-(T/4)| ≤ T by rwa [abs_neg]) (hr.trans hT)).2
  rw [abs_of_nonneg (sub_nonneg.mpr (abs_le.mp ht).2)] at hu
  rw [abs_of_nonneg (sub_nonneg.mpr (abs_le.mp hr).1)] at hl
  rw [abs_of_nonneg (sub_nonneg.mpr hle),spanTime]
  exact le_trans (by linarith only [hu,hl]) (le_abs_self _)

omit q in
theorem endpoint_identity (γ : ℝ → Quantum.TorusAtlas.State) (T d : ℝ) :
    fast c*(2*endpointRadius b γ T d) = fast c*(T/2) - spanTime b γ T + 2*d := by
  have hf := fast_pos u.branch
  rw [endpointRadius,← mul_assoc,mul_sub,mul_comm (fast c) 2,
    mul_div_cancel₀ _ (show 2*fast c ≠ 0 by positivity)]
  ring

theorem radius_bounds (hd : 0 ≤ d) (hL : 2*d < spanTime b γ T) :
    0 ≤ coordinateRadius b γ T d ∧ 4*coordinateRadius b γ T d < T ∧
      (0 < d → 0 < coordinateRadius b γ T d) := by
  have hf := fast_pos u.branch
  have hs := (rates u.branch).1
  have hm := (spanTime_bounds q b).2
  have he := endpoint_identity b γ T d
  have hp : 0 < fast c * 2 := by positivity
  have h₀ : 0 ≤ endpointRadius b γ T d := by
    apply nonneg_of_mul_nonneg_right _ hp
    rw [mul_assoc,he]
    linarith only [hm,hd]
  have h₁ : 4*endpointRadius b γ T d < T := by
    apply lt_of_mul_lt_mul_left _ hf.le
    linarith only [he,hL]
  refine ⟨le_min (div_nonneg hd hs.le) h₀,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) h₁,?_⟩
  intro hd'
  refine lt_min (div_pos hd' hs) ?_
  apply pos_of_mul_pos_right _ hp.le
  rw [mul_assoc,he]
  linarith only [hm,hd']

theorem separated (hr : |r| ≤ T/4) (ht : |t| ≤ T/4)
    (h : 2*coordinateRadius b γ T d < |t-r|) :
    2*d < |τ b γ t - τ b γ r| := by
  rw [coordinateRadius,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)] at h
  rcases min_lt_iff.mp h with h|h
  · rw [← mul_div_assoc,div_lt_iff₀ (rates u.branch).1,mul_comm |t-r|] at h
    exact h.trans_le (comparison q b (hr.trans (by linarith [q.duration]))
      (ht.trans (by linarith [q.duration]))).1
  · have he := mul_lt_mul_of_pos_left h (fast_pos u.branch)
    rw [endpoint_identity] at he
    exact lt_of_lt_of_le (by linarith only [he]) (endpoint_loss q b hr ht)

#print axioms spanTime_independent
#print axioms spanTime_duration
#print axioms spanTime_bounds
#print axioms endpoint_loss
#print axioms radius_bounds
#print axioms separated
end ADM.Slice.Proper
