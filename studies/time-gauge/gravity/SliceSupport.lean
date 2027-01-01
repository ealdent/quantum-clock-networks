import SliceContraction

/-! # Pass the pulse inequality to domain probes -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace GroupLaw
open MeasureTheory Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {W R Y : Op E} {c δ r t a b : ℝ} {x y : E}

/-- An inequality pairing an arbitrary unsmoothed pulse with a smooth test.
This does not differentiate W or assume it preserves the domain. -/
theorem Balanced.support (hu : GroupLaw U) (hl : Lower U c)
    (hb : Balanced U c W R) (hi : W * R = 1) (x y : ↥(domain U)) :
    2 * (⟪energy U y - (c:ℂ) • y.val,W x.val⟫_ℂ).re ≤ form U c x + form U c y := by
  let v := energy U y - (c:ℂ) • y.val
  have hv : Continuous (fun z : E => 2 * (⟪v,z⟫_ℂ).re) := by fun_prop
  apply le_of_tendsto ((hv.tendsto _).comp (orbitAverage_tendsto U hu.joint hu.zero (W x.val)))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h := hb.contraction hu hl hi x hε
  rw [hu.avgForm_eq] at h
  exact (hu.form_support hl (hu.avg (W x.val) ε) y).trans (add_le_add h le_rfl)

omit [CompleteSpace E] in
theorem form_neg (x : ↥(domain U)) : form U c (-x) = form U c x := by
  simp [form]

/-- Insert a smoothed reverse pulse in the free argument and remove
the smoothing only after using the two contraction bounds. -/
theorem Balanced.cross (hu : GroupLaw U) (hl : Lower U c)
    (hb : Balanced U c W R) (hw : Pulse W R) (x y : ↥(domain U)) :
    2 * (⟪energy U y - (c:ℂ) • y.val,W x.val⟫_ℂ).re ≤ form U c x +
      2 * (⟪energy U x - (c:ℂ) • x.val,R y.val⟫_ℂ).re := by
  let k := fun z : ↥(domain U) => energy U z - (c:ℂ) • z.val
  let L := fun v : E => 2 * (⟪k y,W (v + x.val)⟫_ℂ).re
  let M := fun v : E => form U c y + form U c x +
    2 * (⟪k x,v⟫_ℂ).re + form U c y
  have hlc : Continuous L := by unfold L; fun_prop
  have hmc : Continuous M := by unfold M; fun_prop
  have ht := orbitAverage_tendsto U hu.joint hu.zero (R y.val)
  have h : L (R y.val) ≤ M (R y.val) := by
    apply le_of_tendsto_of_tendsto ((hlc.tendsto _).comp ht) ((hmc.tendsto _).comp ht)
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hi := hb.flip.contraction hu hl hw.left y hδ
    rw [hu.avgForm_eq] at hi
    have hp := hb.support hu hl hw.right (hu.avg (R y.val) δ - -x) y
    rw [hu.form_diff,form_neg,Submodule.coe_sub,Submodule.coe_neg,sub_neg_eq_add,
      map_neg,smul_neg,show -energy U x - -((c:ℂ) • x.val) = -(energy U x - (c:ℂ) • x.val) by abel,inner_neg_left,Complex.neg_re,mul_neg,sub_neg_eq_add] at hp
    exact hp.trans (add_le_add (add_le_add (add_le_add hi le_rfl) le_rfl) le_rfl)
  dsimp only [L,M,k] at h
  rw [map_add,← ContinuousLinearMap.mul_apply,hw.right,ContinuousLinearMap.one_apply,
    inner_add_right,Complex.add_re,← hu.form_pair] at h
  linarith
#print axioms Balanced.support
#print axioms form_neg
#print axioms Balanced.cross

end GroupLaw

end ADM.Slice
