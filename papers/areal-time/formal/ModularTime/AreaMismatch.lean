import ModularTime.AreaDeviation
import ModularTime.GowBudget

/-! The mismatch of the WKB initial data with the comparison polynomial.
All expansions are exact rational identities before taking any limits. -/
noncomputable section
namespace ModularTime.Gowdy.Moments
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 900000
variable {h z : ℝ}

def remP (r : ℝ) := (r+2)/(32*r*(r+1)^2)-27/128
def remQ (r x : ℝ) := -1/(32*(r+1)^2)+25/128+x^2/(64*r^5)
def remR (r x : ℝ) := x*(27/64-(r^2+r+1)/(32*r^3*(r+1)))

private theorem ratio_sq (h z : ℝ) : (h/z)^2 = 4*(rate h z ^2-1) := by
  rw [rate_sq,q]; ring

theorem remP_eq (h z : ℝ) :
    adP h z - Track.P h z = h^4 * (remP (rate h z)/z^4) := by
  rw [← mul_div_assoc,mul_comm (h^4),mul_div_assoc,← div_pow]
  unfold adP Track.P remP
  have hr := rate_pos h z
  have hs : 0 < rate h z+1 := by positivity
  rw [show (h/z)^4 = ((h/z)^2)^2 by ring, ratio_sq]
  field_simp
  ring

theorem remQ_eq (h z : ℝ) :
    adQ h z - Track.Q h z = h^4 * (remQ (rate h z) (h/z)/z^4) := by
  rw [← mul_div_assoc,mul_comm (h^4),mul_div_assoc,← div_pow]
  have hr := rate_pos h z
  have hs : 0 < rate h z+1 := by positivity
  have b : adShear h z = (h/z)^3/(8*(rate h z)^2) := by
    rw [adShear_eq,div_pow,div_div]; ring
  unfold adQ Track.Q remQ
  rw [b,show (h/z)^4 = ((h/z)^2)^2 by ring,div_pow,← pow_mul,
    show (h/z)^(3*2) = ((h/z)^2)^3 by ring, ratio_sq]
  field_simp
  ring

theorem remR_eq (h z : ℝ) :
    adR h z - Track.R h z = h^4 * (remR (rate h z) (h/z)/z^4) := by
  rw [← mul_div_assoc,mul_comm (h^4),mul_div_assoc,← div_pow]
  have hr := rate_pos h z
  have hs : 0 < rate h z+1 := by positivity
  have b : adShear h z = (h/z)^3/(8*(rate h z)^2) := by
    rw [adShear_eq,div_pow,div_div]; ring
  unfold adR Track.R remR
  rw [b,show (h/z)^5 = (h/z)^2*(h/z)^3 by ring,
    show (h/z)^4 = (h/z)^2*(h/z)^2 by ring,
    show (h/z)^3 = (h/z)^2*(h/z) by ring,ratio_sq]
  field_simp
  ring

def scaled (h z : ℝ) :=
  Track.normSq (remP (rate h z)/z^4) (remQ (rate h z) (h/z)/z^4)
    (remR (rate h z) (h/z)/z^4)

theorem mismatch_eq (h z : ℝ) : mismatch h z = h^8 * scaled h z := by
  unfold mismatch scaled
  rw [remP_eq,remQ_eq,remR_eq]
  unfold Track.normSq; ring

theorem at_zero (z : ℝ) : scaled 0 z = 9/(128*z^8) := by
  norm_num [scaled,rate,q,Track.normSq,remP,remQ,remR]
  ring

theorem scaled_limit (z : ℝ) : Tendsto (fun n => scaled (tick n) z) atTop (𝓝 (9/(128*z^8))) := by
  have hc : Continuous (fun h => scaled h z) := by
    unfold scaled Track.normSq remP remQ remR
    have h1 : Continuous (fun h => rate h z) := by unfold rate q; fun_prop
    fun_prop (disch := intro x; have := rate_pos x z; positivity)
  rw [← at_zero]
  exact (hc.tendsto 0).comp small_tick

end ModularTime.Gowdy.Moments
