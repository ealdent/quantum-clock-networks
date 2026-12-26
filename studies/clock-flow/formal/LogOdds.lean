import ClockFlow.ShiftLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Independent tensor factors multiply the two ordered second
moments. Their normalized imbalance transforms fractionally. -/
noncomputable section
namespace ClockFlow.Calibration
open Real

def bias (p q : ℝ) := (p-q)/(p+q)
def plus (d t : ℝ) := (d+t)/(1+d*t)
def odds (d : ℝ) := log ((1+d)/(1-d))

variable {p q a b d t : ℝ}

theorem bias_open (hp : 0 < p) (hq : 0 < q) : |bias p q| < 1 := by
  rw [bias,abs_div,abs_of_pos (add_pos hp hq),div_lt_one (add_pos hp hq),abs_lt]
  constructor <;> linarith

theorem equivalent (hd : |d| ≤ 1) (ht : |t| < 1) :
    0 < 1-|t| ∧ 1-|t| ≤ 1+d*t ∧ 1+d*t ≤ 1+|t| := by
  have v : |d*t| ≤ |t| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hd
  rw [abs_le] at v
  exact ⟨by linarith,by linarith,by linarith⟩

theorem weighted (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    (p+q)*(a+b)*(1+bias p q*bias a b) = 2*(p*a+q*b) := by
  unfold bias
  field_simp
  ring

theorem tensor (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    bias (p*a) (q*b) = plus (bias p q) (bias a b) := by
  have h := equivalent (bias_open hp hq).le (bias_open ha hb)
  rw [plus,eq_div_iff (h.1.trans_le h.2.1).ne']
  unfold bias
  field_simp
  ring

theorem read_ratio (hp : 0 < p) (hq : 0 < q) : odds (bias p q) = log p - log q := by
  have k := bias_open hp hq
  have g : 0 < 1-bias p q := sub_pos.mpr ((le_abs_self _).trans_lt k)
  rw [odds,← log_div hp.ne' hq.ne']
  congr 1
  rw [div_eq_div_iff g.ne' hq.ne']
  unfold bias
  field_simp
  ring

theorem spectator (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    odds (plus (bias p q) (bias a b)) = odds (bias p q) + (log a-log b) := by
  rw [← tensor hp hq ha hb,read_ratio hp hq,read_ratio (mul_pos hp ha) (mul_pos hq hb),
    log_mul hp.ne' ha.ne',log_mul hq.ne' hb.ne']
  ring

theorem canonical (d : ℝ) : bias (1+d) (1-d) = d := by
  unfold bias
  rw [show 1+d+(1-d) = 2 by ring]
  ring

theorem observer (hd : |d| < 1) (ha : 0 < a) (hb : 0 < b) :
    odds (plus d (bias a b)) = odds d + log (a/b) := by
  have v := abs_lt.mp hd
  have j := spectator (p := 1+d) (q := 1-d) (by linarith) (by linarith) ha hb
  rw [canonical d] at j
  rw [log_div ha.ne' hb.ne']
  exact j

end ClockFlow.Calibration
