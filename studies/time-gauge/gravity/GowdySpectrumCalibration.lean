import GowdySpectrumRebase

/-!
# Two area parameters from mode-resolved line spacings

The gap between the zero-occupation state and the balanced two-quantum
state at site k removes all scalar subtractions. Its leading coefficient
gives t-a. The harmonic coefficient gives 1/a-1/t. Both are recovered
even with a summable error in the spacings.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


namespace Calibration
open Occupation

variable {s r a t b u : ℝ}

/-- The signed spacing multiplied by the circumference and divided by four. -/
def line (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (i : ℕ) : ℝ :=
  Back.period/4 * (reading hs ha ht (pairAt i) - reading hs ha ht empty)

theorem preparation (hs : 0 < s) (hr : 0 < r) (ha : 0 < a) (ht : 0 < t) (i : ℕ) :
    line hs ha ht i = line hr ha ht i := by
  rw [line,line,Rebase.readings hs hr ha ht,Rebase.readings hs hr ha ht]

theorem forward_line (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (h : a < t) (i : ℕ) :
    line hs ha ht i = frequency ((accumulated hs ha ht).F i) := by
  simp only [line,reading,if_pos h,pair_energy,empty_value]
  have hp := positive_period.ne'
  field_simp
  ring

theorem reverse_line (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (i : ℕ) :
    line hs ht ha i = -line hs ha ht i := by
  rcases lt_trichotomy a t with h|h|h
  · simp only [line,reading,if_pos h,if_neg h.not_gt]
    ring
  · subst t
    simp [line,reading]
  · simp only [line,reading,if_pos h,if_neg h.not_gt]
    ring

def model (a t : ℝ) (i : ℕ) := (t-a)*freq i/2+(1/a-1/t)/16/freq i

def Fits (f : ℕ → ℝ) (a t : ℝ) := Summable fun i => f i - model a t i

theorem forward_fits (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (h : a < t) :
    Fits (line hs ha ht) a t := by
  refine ((forward hs ha ht h).offset_summable.mul_left (1/2)).congr fun i => ?_
  rw [forward_line hs ha ht h,offset]
  have e : (accumulated hs ha ht).c i = model a t i := integratedCounter_eq (freq_pos i) ha ht
  rw [e]
  ring

theorem lines_fit (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) : Fits (line hs ha ht) a t := by
  rcases lt_trichotomy a t with h|h|h
  · exact forward_fits hs ha ht h
  · subst t
    simp [Fits,line,reading,model]
    exact summable_zero
  · have e := forward_fits hs ht ha h
    unfold Fits at *
    refine e.neg.congr fun i => ?_
    rw [reverse_line hs ha ht i,model,model]
    ring

def harmonicSum (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 1/freq i

def leading (f : ℕ → ℝ) (n : ℕ) := 2*f n / freq n

def residual (f : ℕ → ℝ) (d : ℝ) (n : ℕ) :=
  16 * (∑ i ∈ Finset.range n, (f i - d*freq i/2)) / harmonicSum n

theorem harmonic_diverges : Tendsto harmonicSum atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

namespace Fits
variable {f g : ℕ → ℝ} (h : Fits f a t)
include h

theorem noise (e : Summable fun i => g i - f i) : Fits g a t := by
  unfold Fits at *
  exact (e.add h).congr fun i => by ring

theorem elapsed : Tendsto (leading f) atTop (𝓝 (t-a)) := by
  unfold Fits at h
  have e : Tendsto (fun i => (1/a-1/t)/16/freq i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop freq_tendsto
  have he := ((h.tendsto_atTop_zero.add e).const_mul 2).div_atTop freq_tendsto
  have he' := he.const_add (t-a)
  rw [add_zero] at he'
  refine he'.congr' (Eventually.of_forall fun i => ?_)
  simp only [leading,model]
  have hp := (freq_pos i).ne'
  field_simp
  ring

theorem inverse_difference :
    Tendsto (residual f (t-a)) atTop (𝓝 (1/a-1/t)) := by
  unfold Fits at h
  have he := (h.hasSum.tendsto_sum_nat.const_mul 16).div_atTop harmonic_diverges
  have he' := he.const_add (1/a-1/t)
  rw [add_zero] at he'
  refine he'.congr' ?_
  filter_upwards [harmonic_diverges.eventually (eventually_gt_atTop 0)] with n hn
  simp only [residual,model]
  have hc : (∑ i ∈ Finset.range n, (f i - ((t-a)*freq i/2+(1/a-1/t)/16/freq i))) =
      (∑ i ∈ Finset.range n, (f i - (t-a)*freq i/2)) - (1/a-1/t)/16 * harmonicSum n := by
    unfold harmonicSum
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hc]
  field_simp
  ring_nf

theorem identifies (ha : 0 < a) (ht : 0 < t) (hb : 0 < b) (hu : 0 < u)
    (hne : t ≠ a) (h' : Fits f b u) : a = b ∧ t = u := by
  have hd : t-a = u-b := tendsto_nhds_unique h.elapsed h'.elapsed
  have hi := h.inverse_difference
  rw [hd] at hi
  have hc : 1/a-1/t = 1/b-1/u := tendsto_nhds_unique hi h'.inverse_difference
  have he : (t-a)*(b*u) = (u-b)*(a*t) := by
    field_simp at hc
    linarith
  rw [←hd] at he
  have hp := mul_left_cancel₀ (sub_ne_zero.mpr hne) he
  have eq : (a-b)*(t+b) = 0 := by nlinarith
  have hab := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (by positivity))
  exact ⟨hab,by linarith⟩

end Fits

theorem endpoints (hs : 0 < s) (hr : 0 < r) (ha : 0 < a) (ht : 0 < t)
    (hb : 0 < b) (hu : 0 < u) (hne : t ≠ a)
    (h : Summable fun i => line hs ha ht i - line hr hb hu i) : a = b ∧ t = u :=
  (lines_fit hs ha ht).identifies ha ht hb hu hne ((lines_fit hr hb hu).noise h)

#print axioms preparation
#print axioms lines_fit
#print axioms Fits.elapsed
#print axioms Fits.inverse_difference
#print axioms endpoints
end Calibration
end ADM.Gowdy.Operator.Spectrum
