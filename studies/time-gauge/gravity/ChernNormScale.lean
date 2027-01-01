import ChernNorm
import HJHomogeneous

/-! # The self-pairing is not determined by the Chern–Simons value

Keeping the label fixed, pure metric rescalings can realize every
strictly positive response for every strictly positive fixed lapse.
-/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 940000

open HJ

theorem self_weight (N : R) :
    scaleAt (pairAt N (ofLabel label) (ofLabel label)) =
      (-3/2:ℝ) • pairAt N (ofLabel label) (ofLabel label) := by
  have he : scaleAt (ofLabel label) = 0 := by
    rw [show scaleAt (ofLabel label) = (0:ℝ) • ofLabel label from weight_zero, zero_smul]
  rw [HJ.scale_pair, he, map_zero, LinearMap.zero_apply, map_zero, add_zero, add_zero]

theorem fixed_value_range :
    ∃ z : Q, ∀ N : R, (∀ x, 0 < eval x N) → ∀ t : ℝ, 0 < t → ∃ s : ℝ,
      region.calculus.value (rescale s z) label = region.calculus.value z label ∧
      (pairAt N (ofLabel label) (ofLabel label)).val (rescale s z) = t := by
  obtain ⟨z,hz⟩ := momentum_nonzero
  refine ⟨z,?_⟩
  intro N hn t ht
  let v := (pairAt N (ofLabel label) (ofLabel label)).val z
  have hv : 0 < v := (lapse_pos_iff hn z).mpr hz
  let s := (-2/3:ℝ) * Real.log (t/v)
  refine ⟨s,?_,?_⟩
  · simpa only [zero_mul, Real.exp_zero, one_mul, ofLabel_eval] using
      (finite_weight s z (a := ofLabel label) (r := 0) weight_zero)
  · rw [finite_weight s z (self_weight N), show -3/2 * s = Real.log (t/v) by unfold s; ring,
      Real.exp_log (div_pos ht hv)]
    exact div_mul_cancel₀ t hv.ne'

/-- Even an arbitrary single-valued function of the Chern–Simons label
cannot reproduce its kinetic self-pairing on every configuration. -/
theorem no_scalar_formula {N : R} (hn : ∀ x, 0 < eval x N) (F : ℝ → ℝ) :
    ¬ ∀ z : Q, (pairAt N (ofLabel label) (ofLabel label)).val z =
      F (region.calculus.value z label) := by
  intro h
  obtain ⟨z,hz⟩ := fixed_value_range
  obtain ⟨s,hs,hs'⟩ := hz N hn 1 one_pos
  obtain ⟨r,hr,hr'⟩ := hz N hn 2 (by norm_num)
  rw [h, hs] at hs'
  rw [h, hr, hs'] at hr'
  norm_num at hr'

#print axioms self_weight
#print axioms fixed_value_range
#print axioms no_scalar_formula
end ADM.Quantum.Chern
