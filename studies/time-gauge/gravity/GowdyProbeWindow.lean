import GowdyProbeTwo

/-! # Uniform inverse stability on separated positive windows -/
noncomputable section
namespace ADM.Gowdy.Operator.Probe
open MeasureTheory Weyl Physical Renorm Product Filter UV Spectrum
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048
open ProbabilityTheory Calibration
open scoped ENNReal

namespace TwoMode


def floorGap (M g : ℝ) := g/M^2

def ratioBound (r M g d q : ℝ) :=
  (d*(M/r^2)+M*q) / ((floorGap M g / 2)*floorGap M g)

def bound (r M g d q : ℝ) :=
  ((d*(d+2*M) + 4*ratioBound r M g d q)/(2*r) + d)/2

def confidence (r M g u k : ℝ) :=
  bound r M g (D (bias r M + u) k) (Q (bias r M + u) k)

variable {r M g s a t u : ℝ} {i : ℕ}

namespace Window
variable (w : Window r M g s a t)
include w

theorem lower : 0 < floorGap M g := div_pos w.separation (pow_pos w.hi _)

theorem gap_bounds : floorGap M g ≤ |1/a-1/t| ∧ |1/a-1/t| ≤ M/r^2 := by
  have ha := w.ha
  have ht := w.ht
  have hr := w.positive
  have he : 1/a-1/t = (t-a)/(a*t) := by field_simp
  rw [he,abs_div,abs_of_pos (mul_pos ha ht),floorGap,sq,sq]
  exact ⟨div_le_div₀ (abs_nonneg _) w.apart (mul_pos ha ht)
    (mul_le_mul w.start_le w.stop_le ht.le w.hi.le),
    div_le_div₀ w.hi.le w.width (mul_pos hr hr)
      (mul_le_mul w.start w.stop hr.le ha.le)⟩

theorem ratio_bound {d q : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) :
    ratioRadius (t-a) (1/a-1/t) d q ≤ ratioBound r M g d q := by
  have hm := w.hi
  have hr := w.positive
  have hg := w.lower
  unfold ratioRadius ratioBound
  refine div_le_div₀ (by positivity) ?_ (mul_pos (half_pos hg) hg) ?_
  · exact add_le_add (mul_le_mul_of_nonneg_left w.gap_bounds.2 hd)
      (mul_le_mul_of_nonneg_right w.width hq)
  · exact mul_le_mul (div_le_div_of_nonneg_right w.gap_bounds.1 (by norm_num))
      w.gap_bounds.1 hg.le (by positivity)

theorem total_bound {d q : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) :
    (sumRadius a t d q + d)/2 ≤ bound r M g d q := by
  have hm := w.hi
  have hr := w.positive
  have hg := w.lower
  have hb : 0 ≤ ratioBound r M g d q := by unfold ratioBound; positivity
  unfold bound sumRadius
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine add_le_add (div_le_div₀ (by positivity) ?_ (by positivity)
    (by linarith [w.start,w.stop])) le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left w.width (by norm_num))) hd)
    (mul_le_mul_of_nonneg_left (w.ratio_bound hd hq) (by norm_num))

theorem reconstruction {x y : ℝ}
    (hx : |x-target s a t i| ≤ u / freq i^2)
    (hy : |y-target s a t (partner i)| ≤ u / freq i^2)
    (hc : Q (bias r M + u) (freq i) ≤ floorGap M g / 2) :
    dist (decode (freq i) x y) (a,t) ≤ confidence r M g u (freq i) := by
  obtain ⟨hd,hq⟩ := w.calibrated hx hy
  have he := sum_stability w.ha w.ht w.ne hd hq
    (hc.trans (div_le_div_of_nonneg_right w.gap_bounds.1 (by norm_num)))
  apply le_trans _ (w.total_bound ((abs_nonneg _).trans hd) ((abs_nonneg _).trans hq))
  rw [abs_le] at hd he
  simp only [Prod.dist_eq,Real.dist_eq,decode,solve,max_le_iff,abs_le]
  constructor <;> constructor <;> linarith only [hd,he]

end Window

theorem Q_limit (C : ℝ) : Tendsto (fun i => Q C (freq i)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop freq_tendsto

theorem D_limit (C : ℝ) : Tendsto (fun i => D C (freq i)) atTop (𝓝 0) := by
  have h : Tendsto (fun i => freq i ^ 3) atTop atTop :=
    tendsto_atTop_mono (fun i => by
      change freq i ≤ freq i ^ 3
      simpa using pow_le_pow_right₀ (freq_ge i) (by norm_num : 1 ≤ (3:ℕ))) freq_tendsto
  exact tendsto_const_nhds.div_atTop h

theorem confidence_limit (r M g u : ℝ) :
    Tendsto (fun i => confidence r M g u (freq i)) atTop (𝓝 0) := by
  have d := D_limit (bias r M + u)
  have q := Q_limit (bias r M + u)
  have p := ((d.mul_const (M/r^2)).add (q.const_mul M)).div_const
    ((floorGap M g/2)*floorGap M g)
  have h := ((((d.mul (d.add_const (2*M))).add (p.const_mul 4)).div_const (2*r)).add d).div_const 2
  simp only [mul_zero,zero_mul,zero_add,zero_div] at h
  exact h

#print axioms Window.gap_bounds
#print axioms Window.reconstruction
#print axioms confidence_limit
end TwoMode
end ADM.Gowdy.Operator.Probe
