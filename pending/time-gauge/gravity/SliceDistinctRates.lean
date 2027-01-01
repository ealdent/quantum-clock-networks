import SliceDistinctBase

/-! # Separation of two shear readings over the full common interval -/
noncomputable section
namespace ADM.Slice.Distinct
open Filter Set Quantum
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusAtlas.Homogeneous
open Quantum.Motion (Launch launch)
open Quantum.Motion.Readout (pointer speed speed_pos)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

variable {s c a δ p T ε p₁ T₁ ε₁ p₂ T₂ ε₂ r t : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}

variable {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}

theorem speed_gap (h : Separated q₁ q₂) (ha : 0 < a) :
    4 * speed u a j p₂ < speed u a j p₁ / 2 := by
  unfold Separated at h
  unfold speed
  linarith only [mul_lt_mul_of_pos_left h (inv_pos.mpr ha)]

theorem signal_increment (h : Separated q₁ q₂)
    {r₁ r₂ t₁ t₂ : ℝ} (hr₁ : |r₁| ≤ T₁) (hr₂ : |r₂| ≤ T₂)
    (ht₁ : |t₁| ≤ T₁) (ht₂ : |t₂| ≤ T₂) (hr : r₁ ≤ t₁) (he : t₁-r₁ = t₂-r₂) :
    initialSpeed u j p₁ / 4 * (t₁-r₁) ≤
      (signal u γ₁ j t₁ - signal u γ₂ j t₂) - (signal u γ₁ j r₁ - signal u γ₂ j r₂) := by
  have hf := (q₁.clock.bounds (q₁.inside hr₁) (q₁.inside ht₁) hr).1
  have hs := (q₂.clock.bounds (q₂.inside hr₂) (q₂.inside ht₂) (by linarith only [he,hr])).2
  rw [← he] at hs
  unfold Separated at h
  linarith only [hf,hs,mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr hr)]

theorem increment (h : Separated q₁ q₂) (ha : 0 < a)
    (hr : |r| ≤ min T₁ T₂) (ht : |t| ≤ min T₁ T₂) (hrt : r ≤ t) :
    speed u a j p₁ * (t-r) / 2 ≤ (pointer u a γ₁ j t - pointer u a γ₂ j t) -
      (pointer u a γ₁ j r - pointer u a γ₂ j r) := by
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr
  obtain ⟨ht₁,ht₂⟩ := le_min_iff.mp ht
  have hd := signal_increment h hr₁ hr₂ ht₁ ht₂ hrt rfl
  unfold pointer speed
  linarith only [mul_le_mul_of_nonneg_left hd (inv_pos.mpr ha).le]

theorem separation (h : Separated q₁ q₂) (ha : 0 < a) (ht : 0 < t)
    (hm : t ≤ min T₁ T₂) :
    speed u a j p₁ * t / 2 ≤ pointer u a γ₁ j t - pointer u a γ₂ j t := by
  have hz : |(0:ℝ)| ≤ min T₁ T₂ := by rw [abs_zero]; exact ht.le.trans hm
  have hd := increment h ha hz (by rwa [abs_of_pos ht] : |t| ≤ min T₁ T₂) ht.le
  simpa only [sub_zero,pointer,q₁.clock.zero,q₂.clock.zero,mul_zero] using hd

/-- Each bound applies to the whole two-sided certified interval. -/
theorem magnitude (q : Launch u a j p T ε γ) (ha : 0 < a) (ht : |t| ≤ T) :
    speed u a j p * |t| ≤ |pointer u a γ j t| ∧
      |pointer u a γ j t| ≤ 4 * speed u a j p * |t| := by
  unfold speed pointer
  rw [abs_mul,abs_of_pos (inv_pos.mpr ha)]
  have pos := q.clock.forward
  rcases le_total 0 t with hp|hn
  · obtain ⟨h₁,h₂⟩ := q.clock.bounds q.clock.start (q.inside ht) hp
    rw [q.clock.zero,sub_zero,sub_zero] at h₁ h₂
    rw [abs_of_nonneg hp,abs_of_nonneg ((mul_nonneg (half_pos pos).le hp).trans h₁)]
    constructor
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr ha).le
    linarith only [mul_le_mul_of_nonneg_left h₂ (inv_pos.mpr ha).le]
  obtain ⟨h₁,h₂⟩ := q.clock.bounds (q.inside ht) q.clock.start hn
  rw [q.clock.zero,zero_sub,zero_sub] at h₁ h₂
  have hn' := (mul_nonneg (half_pos pos).le (neg_nonneg.mpr hn)).trans h₁
  rw [abs_of_nonpos hn,abs_of_nonpos (neg_nonneg.mp hn')]
  constructor
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr ha).le
  linarith only [mul_le_mul_of_nonneg_left h₂ (inv_pos.mpr ha).le]

/-- A lower bound in terms of the two observation times. -/
theorem candidate_gap (h : Separated q₁ q₂) (ha : 0 < a)
    (hr : |r| ≤ T₁) (ht : |t| ≤ T₂) :
    speed u a j p₁ * (|r| - |t|/2) ≤ |pointer u a γ₁ j r - pointer u a γ₂ j t| := by
  have h₁ := (magnitude q₁ ha hr).1
  have h₂ := (magnitude q₂ ha ht).2
  have h₃ := mul_le_mul_of_nonneg_right (speed_gap h ha).le (abs_nonneg t)
  have h₄ := (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub
    (pointer u a γ₁ j r) (pointer u a γ₂ j t))
  linarith only [h₁,h₂,h₃,h₄]

/-- To match any nonzero fast reading the slow clock must run more than twice as long. -/
theorem candidate_times (h : Separated q₁ q₂) (hr : |r| ≤ T₁) (ht : |t| ≤ T₂)
    (he : signal u γ₁ j r = signal u γ₂ j t) :
    (r = 0 ∧ t = 0) ∨ 2 * |r| < |t| := by
  have ha := q₁.duration.trans_le q₁.segment.interval
  have h₁ := (magnitude q₁ ha hr).1
  have h₂ := (magnitude q₂ ha ht).2
  rw [pointer,he,← pointer] at h₁
  have hp := speed_pos ha q₁.clock
  by_cases hn : t = 0
  · rw [hn] at h₁
    rw [hn,abs_zero,mul_zero] at h₂
    exact Or.inl ⟨by_contra fun hne => (mul_pos hp (abs_pos.mpr hne)).not_ge (h₁.trans h₂),hn⟩
  have h₃ := mul_lt_mul_of_pos_right (speed_gap h ha) (abs_pos.mpr hn)
  right
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [h₁,h₂,h₃]

#print axioms speed_gap
#print axioms signal_increment
#print axioms increment
#print axioms separation
#print axioms magnitude
#print axioms candidate_gap
#print axioms candidate_times
end ADM.Slice.Distinct
