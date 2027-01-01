import GowdyVolumeAdvectShift
import GowdyVolumeFlowProduct

/-! # Characteristics for an integrated transport equation

If the spatial derivative of the time primitive times the speed equals
the initial profile minus the current profile, the latter is an exact
translate of the initial profile. No differentiability of the profile
in time is required.
-/

noncomputable section
namespace ADM.Gowdy.VolumeAdvect
open Filter Set MeasureTheory History
open VolumeLocalClosed (HasLocal)
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1100000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {h z : ℝ → Kin E} {a b v : ℝ}

private theorem primitive_rate (hc : Continuous h) (a t : ℝ) :
    HasDerivAt (fun q => ∫ s in a..q, h s) (h t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem characteristic (hc : Continuous h) {r : ℝ} {y : Kin E}
    (hd : HasLocal (⇑(∫ s in a..r, h s)) (⇑y))
    (hz : v • y = h a - h r) (t : ℝ) :
    HasDerivAt (fun q => shift (v*(t-q)) (∫ s in a..q, h s))
      (shift (v*(t-r)) (h a)) r := by
  have hb : HasDerivAt (fun q => v*(t-q)) (-v) r := by
    simpa only [zero_sub, mul_neg, mul_one] using
      ((hasDerivAt_const r t).sub (hasDerivAt_id' r)).const_mul v
  have hu : Continuous (fun p : ℝ × Kin E => shift (v*(t-p.1)) p.2) :=
    shift_joint.comp ((continuous_const.mul
      (continuous_const.sub continuous_fst)).prodMk continuous_snd)
  have he := (shift_derivative hd (v*(t-r))).scomp r hb
  refine (VolumeFlow.varying_unitary (fun q => shift (v*(t-q))) hu (primitive_rate hc a r)
    he).congr_deriv ?_
  rw [neg_smul, smul_neg, neg_neg, ← Complex.coe_smul, ← map_smul,
    Complex.coe_smul, hz, map_sub, add_sub_cancel]

variable (hc : Continuous h)
  (hd : ∀ r ∈ Icc a b, HasLocal (⇑(∫ s in a..r, h s)) (⇑(z r)))
  (hz : ∀ r ∈ Icc a b, v • z r = h a - h r)

include hc hd hz

theorem transported_primitive {t : ℝ} (ht : t ∈ Icc a b) :
    (∫ q in a..t, h q) = ∫ q in a..t, shift (v*(q-a)) (h a) := by
  have he (r : ℝ) (hr : r ∈ uIcc a t) :
      HasDerivAt (fun q => shift (v*(t-q)) (∫ s in a..q, h s))
        (shift (v*(t-r)) (h a)) r := by
    rw [uIcc_of_le ht.1] at hr
    have hr' : r ∈ Icc a b := ⟨hr.1, hr.2.trans ht.2⟩
    exact characteristic hc (hd r hr') (hz r hr') t
  have hu : Continuous (fun q => shift (v*(t-q)) (h a)) :=
    (shift_cont (h a)).comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hm := intervalIntegral.integral_eq_sub_of_hasDerivAt he (hu.intervalIntegrable a t)
  rw [sub_self, mul_zero, shift_zero, intervalIntegral.integral_same, map_zero, sub_zero] at hm
  have hs := intervalIntegral.integral_comp_sub_left (a := a) (b := t)
    (fun q => shift (v*(q-a)) (h a)) (a+t)
  rw [add_sub_cancel_left, add_sub_cancel_right] at hs
  refine hm.symm.trans (Eq.trans ?_ hs)
  apply intervalIntegral.integral_congr
  intro q _
  dsimp only
  rw [show a+t-q-a = t-q by ring]

theorem transport_on (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b) :
    h t = shift (v*(t-a)) (h a) := by
  have hu : Continuous (fun q => shift (v*(q-a)) (h a)) :=
    (shift_cont (h a)).comp (continuous_const.mul (continuous_id.sub continuous_const))
  have he : EqOn (fun q => ∫ s in a..q, h s)
      (fun q => ∫ s in a..q, shift (v*(s-a)) (h a)) (Icc a b) :=
    fun _ hq => transported_primitive hc hd hz hq
  have ha := (primitive_rate hc a t).hasDerivWithinAt (s := Icc a b)
  have hb := (primitive_rate hu a t).hasDerivWithinAt (s := Icc a b)
  have huv := uniqueDiffOn_Icc hab t ht
  exact (ha.derivWithin huv).symm.trans ((hb.congr he (he ht)).derivWithin huv)

#print axioms characteristic
#print axioms transported_primitive
#print axioms transport_on

end ADM.Gowdy.VolumeAdvect
