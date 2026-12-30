import GowdyProbeWindow

/-! # Finite confidence bound using two frequencies and a vacuum control -/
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


def repeats (i : ℕ) := (i+1)^4

theorem repeats_pos (i : ℕ) : 0 < repeats i := by unfold repeats; positivity

theorem repeats_cast (i : ℕ) : (repeats i:ℝ) = freq i ^ 4 := by simp [repeats,freq]

/-- Elementary uniform bound for the total pair noise. -/
theorem sum_bound {C : ℝ} (hc : 0 ≤ C) (n : ℕ) :
    (∑ j ∈ Finset.range n, C / freq j^2) ≤ 2*C - 2*C/freq n := by
  induction n with
  | zero => simp [freq]
  | succ n ih =>
    rw [Finset.sum_range_succ,show freq (n+1) = freq n + 1 by simp [freq]]
    apply (add_le_add ih le_rfl).trans
    have hp := freq_pos n
    rw [show 2*C - 2*C/freq n + C/freq n^2 ≤ 2*C - 2*C/(freq n + 1) ↔
        C/freq n^2 ≤ 2*C/freq n - 2*C/(freq n + 1) by constructor <;> intro h <;> linarith]
    field_simp
    nlinarith [mul_nonneg hc (sub_nonneg.mpr (freq_ge n))]

def read (i : ℕ) (x : Data) := decode (freq i)
    (contrast i (repeats i) x) (contrast (partner i) (repeats i) x)

theorem read_shifted (i : ℕ) (d : ℕ → ℕ → ℝ) (x : Data) : read i (shifted d x) = read i x :=
  by rw [read,cancel,cancel]; rfl

@[fun_prop] theorem measurable_read (i : ℕ) : Measurable (read i) := by
  have h := measurable_contrast i (repeats i)
  have h' := measurable_contrast (partner i) (repeats i)
  unfold read decode solve duration inverseGap
  fun_prop

variable {r M g s a t u : ℝ} {i : ℕ}

namespace Window
variable (w : Window r M g s a t)
include w

theorem pair_bound : pairPower s a t ≤ 2 * pairBound r M ^ 2 := by
  have hs := integrated_pair_summable w.hs w.ha w.ht
  refine le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun n => ?_)
  refine (Finset.sum_le_sum (fun j _ => integrated_pair_bound (freq_ge j)
    w.positive w.reference w.start w.stop w.width)).trans ?_
  exact (sum_bound (sq_nonneg _) n).trans (sub_le_self _ (by
    have h := freq_pos n
    positivity))

theorem tail {μ : Measure Data} [IsProbabilityMeasure μ] (e : Trials w.hs w.ha w.ht μ)
    (i j : ℕ) (hu : 0 < u) :
    μ.real {x | u/freq i^2 ≤ |contrast j (repeats i) x - target s a t j|} ≤
      3 * pairBound r M ^ 2 / u^2 := by
  have hp := freq_pos i
  have h := e.shot_bound j (repeats_pos i) (div_pos hu (pow_pos hp 2))
  have hc : coupling s a t j ≤ pairPower s a t :=
    (integrated_pair_summable w.hs w.ha w.ht).le_tsum j (fun _ _ => sq_nonneg _)
  have hz : 0 ≤ pairPower s a t := (sq_nonneg _).trans hc
  have hz' : 0 ≤ coupling s a t j := sq_nonneg _
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [repeats_cast,ENNReal.toReal_ofReal (by positivity)] at h'
  apply h'.trans
  rw [show (pairPower s a t / 2 + coupling s a t j) / freq i ^ 4 / (u / freq i ^ 2) ^ 2 =
      (pairPower s a t / 2 + coupling s a t j) / u^2 by field_simp]
  exact div_le_div_of_nonneg_right (by linarith [w.pair_bound]) (sq_nonneg _)

theorem risk {μ : Measure Data} [IsProbabilityMeasure μ] (e : Trials w.hs w.ha w.ht μ)
    (hu : 0 < u) (hc : Q (bias r M + u) (freq i) ≤ floorGap M g/2) :
    μ.real {x | confidence r M g u (freq i) < dist (read i x) (a,t)} ≤
      6 * pairBound r M ^ 2 / u^2 := by
  have h := add_le_add (w.tail e i i hu) (w.tail e i (partner i) hu)
  refine (measureReal_mono ?_).trans (((measureReal_union_le _ _).trans h).trans ?_)
  · intro x hx
    by_contra he
    simp only [Set.mem_union,Set.mem_setOf_eq,not_or,not_le] at he
    exact (w.reconstruction he.1.le he.2.le hc).not_gt hx
  · exact le_of_eq (by ring)

end Window

#print axioms repeats_cast
#print axioms measurable_read
#print axioms Window.pair_bound
#print axioms Window.tail
#print axioms Window.risk
end TwoMode
end ADM.Gowdy.Operator.Probe
