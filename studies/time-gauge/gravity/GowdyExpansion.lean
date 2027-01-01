import GowdySignalBound

/-! # The term that is invisible in the limiting power spectrum -/
noncomputable section
namespace ADM.Gowdy.Signal
open Real UV Filter
open scoped Topology
set_option maxHeartbeats 970000

def cost (s t : ℝ) := |t-s| / (2*(min s t)^4) + 1/(8*s^3)
def signal (s t : ℝ) (n : ℕ) := freq n ^ 2 * (P (freq n) s t - 1)
def carrier (s t : ℝ) (n : ℕ) := A s * cos (freq n * (2*(t-s))) - A t

variable {k s t : ℝ}

theorem at_start (hk : 0 < k) (hs : 0 < s) (t : ℝ) :
    rotated k s t s =
      A s * cos (phase k t s) - 1/(8*k*s^3) * sin (phase k t s) := by
  simp only [rotated,evenPart,oddPart,P,C,cross,Step.position,scaled,
    (launch_data hk hs 1 0).1,(launch_data hk hs 1 0).2,
    (launch_data hk hs 0 1).1,(launch_data hk hs 0 1).2]
  ring

theorem at_end (k s t : ℝ) : rotated k s t t = k^2 * (P k s t-1)+A t := by
  simp [rotated,phase,evenPart]

theorem expansion (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    |k^2*(P k s t - 1) - (A s*cos (phase k t s) - A t)| ≤ cost s t / k := by
  have hp := lt_min hs ht
  have h := move_bound hk hp (min_le_left _ _) (min_le_right _ _)
  have hb : |1/(8*k*s^3) * sin (phase k t s)| ≤ 1/(8*k*s^3) := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 1/(8*k*s^3))]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  rw [at_start hk hs,at_end] at h
  have he : cost s t/k = 1/(2*k*(min s t)^4)*|t-s|+1/(8*k*s^3) := by
    unfold cost; field_simp
  rw [he]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1,(abs_le.mp hb).2],
    by linarith [(abs_le.mp h).2,(abs_le.mp hb).1]⟩

theorem carrier_bound (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    |signal s t n - carrier s t n| ≤ cost s t / freq n := by
  rw [signal,carrier,show freq n * (2*(t-s)) = phase (freq n) t s by unfold phase; ring]
  exact expansion (freq_pos n) hs ht

theorem error_limit (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => signal s t n - carrier s t n) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _)
    (fun n => by rw [Real.norm_eq_abs]; exact carrier_bound hs ht n)
    (tendsto_const_nhds.div_atTop freq_tendsto)

#print axioms expansion
#print axioms carrier_bound
#print axioms error_limit
end ADM.Gowdy.Signal
