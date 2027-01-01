import GowdyRenormPairPath
import Mathlib.MeasureTheory.Function.L2Space

/-!
# An actual Hilbert space of pair coefficients

The auxiliary value zero for nonpositive inputs only permits ambient
real differentiation. All conclusions concern strictly positive areas.
-/
noncomputable section
namespace ADM.Gowdy.Renorm
open Set Filter MeasureTheory
open UV (freq freq_pos)
open scoped Topology
set_option maxHeartbeats 950000

abbrev Pairs := Lp ℂ 2 (Measure.count : Measure ℕ)

variable {s a b t u : ℝ}

theorem pairs_summable (v : Pairs) : Summable (fun n => ‖v n‖ ^ 2) := by
  have h := integrable_count_iff.mp (L2.integrable_inner (𝕜 := ℝ) v v)
  simpa only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,abs_pow,abs_norm] using h

theorem pairs_norm (v : Pairs) : ‖v‖^2 = ∑' n, ‖v n‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,
    integral_countable' (L2.integrable_inner (𝕜 := ℝ) v v)]
  simp [measureReal_def,real_inner_self_eq_norm_sq]

theorem pair_mem (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    MemLp (fun n => (integrated (freq n) s a t).pair) 2 Measure.count := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable,
    integrable_count_iff]
  simpa only [Real.norm_eq_abs,abs_pow,abs_norm] using integrated_pair_summable hs ha ht

def pairVector (s a t : ℝ) : Pairs :=
  if h : 0 < s ∧ 0 < a ∧ 0 < t then (pair_mem h.1 h.2.1 h.2.2).toLp _ else 0

theorem pairVector_apply (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (n : ℕ) :
    pairVector s a t n = (integrated (freq n) s a t).pair := by
  rw [pairVector,dif_pos (show 0 < s ∧ 0 < a ∧ 0 < t from ⟨hs,ha,ht⟩)]
  exact Measure.ae_count_iff.mp (pair_mem hs ha ht).coeFn_toLp n

theorem pairVector_norm (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    ‖pairVector s a t‖^2 = pairPower s a t := by
  rw [pairs_norm]
  simp only [pairPower,pairVector_apply hs ha ht]

theorem pairVector_add (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    pairVector s a b + pairVector s b t = pairVector s a t := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (pairVector s a b) (pairVector s b t)] with n hn
  rw [hn,Pi.add_apply,pairVector_apply hs ha hb,pairVector_apply hs hb ht,
    pairVector_apply hs ha ht]
  exact integrated_pair_add (freq_pos n) s ha hb ht

theorem pairVector_sub (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hu : 0 < u) :
    pairVector s a u - pairVector s a t = pairVector s t u := by
  rw [← pairVector_add hs ha ht hu,add_sub_cancel_left]

theorem pairVector_continuous (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    ContinuousAt (pairVector s a) t := by
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have h := (pairPower_small hs ht).sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [← pairVector_norm hs ht hu,Real.sqrt_sq (norm_nonneg _), pairVector_sub hs ha ht hu]

#print axioms pairs_summable
#print axioms pairs_norm
#print axioms pair_mem
#print axioms pairVector_apply
#print axioms pairVector_norm
#print axioms pairVector_add
#print axioms pairVector_sub
#print axioms pairVector_continuous
end ADM.Gowdy.Renorm
