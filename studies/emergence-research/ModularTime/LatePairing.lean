import ModularTime.LateShape

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


def coef (j : ℕ) (f : ℝ → ℝ) := 2 * mean (fun x => f x * tone (freq j) x)
def shifted (z : SeqR) (k : ℕ) := freq k + z k
def entry (z : SeqR) (j k : ℕ) :=
  coef j (tone (shifted z k)) - if k = j then 1 else 0

variable {f g : ℝ → ℝ} {w z : SeqR} {s d : ℝ}

theorem coef_add (j : ℕ) (h : Continuous f) (k : Continuous g) :
    coef j (fun x => f x + g x) = coef j f + coef j g := by
  simp only [coef,add_mul]
  rw [mean_add (h.mul (tone_cont _)) (k.mul (tone_cont _)),mul_add]

theorem coef_sub (j : ℕ) (h : Continuous f) (k : Continuous g) :
    coef j (fun x => f x - g x) = coef j f - coef j g := by
  simp only [coef,sub_mul]
  rw [mean_sub (h.mul (tone_cont _)) (k.mul (tone_cont _)),mul_sub]

theorem coef_tone (j : ℕ) (s : ℝ) (p : 0 < s) (ne : s ≠ freq j) :
    coef j (tone s) = 4*s*(sin s-sin (s/2)*cos (freq j/2)) /
      ((s+freq j)*(s-freq j)) := by
  have a := (add_pos p (freq_pos j)).ne'
  have b := sub_ne_zero.mpr ne
  rw [coef,tc,mean_tone a,mean_tone b,add_div,sub_div,sin_add,sin_sub,
    sin_add,sin_sub,freq_sin,freq_cos,half_sin]
  field_simp
  ring

theorem coef_wave (hw : Summable w) (z : SeqR) (j : ℕ) :
    HasSum (fun k => w k * coef j (tone (z k))) (coef j (wave w z)) := by
  have a := (wave_swap hw z (tone_cont (freq j)) (fun _ _ => tone_abs _ _)).mul_left (2:ℝ)
  unfold coef
  convert a using 2
  ring

theorem same (j : ℕ) (d : ℝ) :
    |coef j (tone (freq j + d)) - 1| ≤ 2*|d| := by
  rw [← show coef j (tone (freq j)) = 1 by simp [coef,orth],
    ← coef_sub _ (tone_cont _) (tone_cont _),coef,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mean_abs (by fun_prop)
  intro x hx
  dsimp only
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (tone_abs _ _)).trans ?_
  simpa using tone_dist hx (freq j+d) (freq j)

def Narrow (z : SeqR) := ∀ k, |z k| ≤ (1/32)/idx k

namespace Narrow
variable (h : Narrow z) {j k : ℕ}

include h

theorem small (k : ℕ) : |z k| ≤ 1/32 :=
  (h k).trans (div_le_self (by norm_num) (idx_ge k))

theorem upper (k : ℕ) : shifted z k ≤ 6.32*idx k := by
  unfold shifted
  linarith [freq_hi k, idx_ge k, (abs_le.mp (h.small k)).2]

theorem lower (k : ℕ) : 6.24*idx k ≤ shifted z k := by
  unfold shifted
  linarith [freq_lo k, idx_ge k, (abs_le.mp (h.small k)).1]

theorem tail (k : ℕ) : π ≤ shifted z k := by
  linarith [h.lower k,idx_ge k,pi_lt_four]

theorem far (e : j ≠ k) :
    6.24 * |idx j-idx k| ≤ |shifted z k-freq j| := by
  have m : |freq k-freq j| = |idx j-idx k| * (2*π) := by
    rw [freq,freq,← sub_mul,abs_mul,abs_sub_comm,abs_of_pos (by positivity : 0 < 2*π)]
  have a := abs_sub_abs_le_abs_sub (freq k-freq j) (shifted z k-freq j)
  rw [show freq k-freq j-(shifted z k-freq j)= -z k by unfold shifted; ring,abs_neg,m] at a
  have x := idx_gap e
  nlinarith [h.small k,mul_le_mul_of_nonneg_left pi_gt_d2.le (abs_nonneg (idx j-idx k))]

theorem away (e : j ≠ k) : shifted z k ≠ freq j :=
  sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le
    (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (idx_gap e))) (h.far e)))

end Narrow

end ModularTime.Alarm

