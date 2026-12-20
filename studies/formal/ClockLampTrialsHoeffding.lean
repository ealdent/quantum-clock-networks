import Formal.ClockLampTrialsTilt

/-!
The centered exponential moment of a Bernoulli draw
is bounded by exp(x²/8), the input to Hoeffding's
inequality for differences of sample means.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampTrials
open Readout Resonance Register Offset Apparatus Grouped

open Set Real
variable {p x : ℝ}

def gap (p x : ℝ) := p*x + x^2/8 - log (moment p x)

theorem dg (w : p ∈ Icc (0:ℝ) 1) (x : ℝ) : HasDerivAt (gap p) (slope p x) x := by
  have m := (dm p x).log (pos w x).ne'
  have d := hasDerivAt_id' x
  have e := ((d.const_mul p).add ((d.pow 2).div_const 8)).sub m
  convert e using 1
  unfold slope tilted
  ring

theorem log_upper (w : p ∈ Icc (0:ℝ) 1) (e : 0 ≤ x) :
    log (moment p x) ≤ p*x + x^2/8 := by
  have j : slope p 0 = 0 := by simp [slope,tilted,moment]
  have h : Differentiable ℝ (gap p) := fun r => (dg w r).differentiableAt
  have m : MonotoneOn (gap p) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) h.continuous.continuousOn
      h.differentiableOn ?_
    intro r l
    rw [(dg w r).deriv,← j]
    exact increasing w (interior_subset l)
  have r := m (Set.left_mem_Ici : (0:ℝ) ∈ Set.Ici 0) (Set.mem_Ici.mpr e) e
  have z : gap p 0 = 0 := by simp [gap,moment]
  rw [z] at r
  exact sub_nonneg.mp r

def centered (p x : ℝ) := p * exp (x*(1-p)) + (1-p) * exp (x*(-p))

theorem upper (w : p ∈ Icc (0:ℝ) 1) (e : 0 ≤ x) :
    centered p x ≤ exp (x^2/8) := by
  have j := (log_le_iff_le_exp (pos w x)).mp (log_upper w e)
  have r : centered p x = moment p x * exp (x*(-p)) := by
    unfold centered moment
    rw [show x*(1-p) = x+x*(-p) by ring,exp_add]
    ring
  rw [r]
  apply (mul_le_mul_of_nonneg_right j (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  ring

theorem hoeffding (w : p ∈ Icc (0:ℝ) 1) (x : ℝ) : centered p x ≤ exp (x^2/8) := by
  rcases le_total 0 x with j | j
  · exact upper w j
  have e := upper (p:=1-p) ⟨sub_nonneg.mpr w.2,sub_le_self _ w.1⟩ (neg_nonneg.mpr j)
  rw [centered,sub_sub_cancel,neg_sq,neg_mul_neg,show -x*p = x*(-p) by ring] at e
  simpa only [centered,add_comm] using e

end ClockNetwork.LampTrials
