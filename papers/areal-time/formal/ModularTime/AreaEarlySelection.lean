import ModularTime.AreaEarlyPrior

/-! Expected visits may be fractional. A threshold bounds even an
adaptive allocation. It attains equality if the available visits
cover the strict superlevel and any remainder falls on a tie. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology Finset
set_option maxHeartbeats 1450000

variable {ι : Type*} {s : Finset ι} {a i : ι → ℝ} {T r : ℝ}

def excessAt (r : ℝ) (x : ℝ) := max (information x-r) 0

theorem excess_envelope (hr : 0 ≤ r) : Envelope (excessAt r) majorant where
  meas := (information_envelope.meas.sub measurable_const).max measurable_const
  cont := fun x hx => ((information_envelope.cont x hx).sub continuousAt_const).max
    continuousAt_const
  int := information_envelope.int
  bound := by
    intro x y hx hxy
    refine le_trans ?_ (information_envelope.bound x y hx hxy)
    rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (le_max_right _ _),abs_of_pos (information_pos y)]
    exact max_le (sub_le_self _ hr) (information_pos y).le

theorem threshold_bound (hr : 0 ≤ r) (ha : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1)
    (ht : ∑ j ∈ s, a j ≤ T) :
    ∑ j ∈ s, a j*i j ≤ T*r + ∑ j ∈ s, max (i j-r) 0 := by
  have h (j) (hj : j ∈ s) : a j*(i j-r) ≤ max (i j-r) 0 := by
    rcases le_total (i j-r) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (ha j hj).1 h).trans (le_max_right _ _)
    exact (mul_le_of_le_one_left h (ha j hj).2).trans (le_max_left _ _)
  have he := sum_le_sum h
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul] at he
  linarith only [he,mul_le_mul_of_nonneg_right ht hr]

theorem threshold_attained (h₀ : ∀ j ∈ s, i j < r → a j = 0)
    (h₁ : ∀ j ∈ s, r < i j → a j = 1) (ht : (T-∑ j ∈ s, a j)*r = 0) :
    ∑ j ∈ s, a j*i j = T*r + ∑ j ∈ s, max (i j-r) 0 := by
  have he (j) (hj : j ∈ s) : max (i j-r) 0 = a j*(i j-r) := by
    rcases lt_trichotomy (i j) r with h|h|h
    · rw [h₀ j hj h,zero_mul,max_eq_right (sub_nonpos.mpr h.le)]
    · rw [h,sub_self,max_self,mul_zero]
    rw [h₁ j hj h,one_mul,max_eq_left (sub_nonneg.mpr h.le)]
  rw [sum_congr rfl he]
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul]
  linarith only [ht]

theorem visits_speed {m : ℕ} {speed : ℕ → ℝ} {p : ℕ → ι → ℝ}
    (h₀ : speed 0 = 0)
    (hs : ∀ k ∈ range m, speed (k+1) - speed k ≤ ∑ j ∈ s, p k j * i j)
    (hv : ∀ j ∈ s, ∑ k ∈ range m, p k j = a j)
    (hr : 0 ≤ r) (ha : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1)
    (ht : ∑ j ∈ s, a j ≤ T) :
    speed m ≤ T*r + ∑ j ∈ s, max (i j-r) 0 := by
  have h := sum_le_sum hs
  rw [sum_range_sub,h₀,sub_zero,sum_comm] at h
  apply h.trans
  apply le_trans _ (threshold_bound (i:=i) hr ha ht)
  exact sum_le_sum fun j hj => by rw [← sum_mul,hv j hj]

end ModularTime.Gowdy.Early
