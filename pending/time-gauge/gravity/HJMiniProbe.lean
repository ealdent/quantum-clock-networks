import HJMiniScale

/-!
# Dilation weight of the kinetic term at arbitrary configurations

A fixed symmetric tensor covector is the derivative of an integrated
linear probe. Its kinetic contraction therefore inherits an exact
dilation weight from the ADM symbol identity.
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

def probe (v : Fields J) : Integrated := ofLabel (region.linearProbe v)

theorem probe_value (z : Q) (v : Fields J) :
    (probe v).val z = pairing v z.val :=
  region.avg_localPair z (region.formLine v) region.coordinateField

theorem probe_momentum (z : Q) {v : Fields J} (hs : project region.flip v = v) :
    momentumAt z (probe v) = v := by
  rw [probe, momentumAt_label]
  exact (region.mom_linearProbe z v).trans hs

theorem pure_pair (z : Q) {v : Fields J} (hv : v none = 0) :
    pairing v (metricDilation.X z) = pairing v z.val := by
  rw [dilation_X, pairing_def, pairing_def]
  refine Finset.sum_congr rfl ?_
  intro j _
  rcases j with _ | ⟨i,k⟩
  · rw [hv, zero_mul, zero_mul]
  · rfl

theorem pure_stretch (r : ℝ) {v : Fields J} (hv : v none = 0) :
    stretch r v = Real.exp r • v := by
  funext j
  cases j with
  | none =>
    change v none = Real.exp r • v none
    rw [hv, smul_zero]
  | some i => rfl

theorem probe_weight {v : Fields J} (hs : project region.flip v = v) (hv : v none = 0) :
    scaleAt (probe v) = probe v := by
  apply Subtype.ext
  funext z
  rw [scaleAt, directionAt_eval, probe_momentum z hs, probe_value]
  exact pure_pair z hv

theorem kinetic_rescale (r : ℝ) (z : Q) {v : Fields J}
    (hs : project region.flip v = v) (hv : v none = 0) :
    kinetic (rescale r z) v = Real.exp (r / 2) * kinetic z v := by
  have hw : scaleAt (pairAt 1 (probe v) (probe v)) =
      (1/2 : ℝ) • pairAt 1 (probe v) (probe v) := by
    rw [scale_pair, probe_weight hs hv]
    generalize pairAt 1 (probe v) (probe v) = a
    apply Subtype.ext
    funext y
    simp only [Submodule.coe_add, Pi.add_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul]
    ring
  have e := finite_weight r z hw
  rw [pairAt_eval, pairAt_eval, probe_momentum _ hs, probe_momentum _ hs,
    one_div, inv_mul_eq_div] at e
  exact e

/-- Unit metric direction at the flat origin. These conditions are proved
below for both polarizations and all their real unit superpositions. -/
structure UnitTensor (v : Fields J) : Prop where
  projected : project region.flip v = v
  pure : v none = 0
  centered : pairing v background.val = 0
  norm : pairing v v = 1
  tangent : pairing (momentumAt background volume) v = 0

theorem polarized_unit (k : ℕ) (b d : ℝ) (hk : 0 < k) (hu : b^2 + d^2 = 1) :
    UnitTensor (polarizedMode k b d) := by
  have ht : pairing (polarizedMode k b d) (metricDilation.X background) = 0 := by
    simpa only [tensorDual, neg_zero, Real.exp_zero, one_smul, rescale_zero] using
      tensorDual_dilation 0 k b d
  refine ⟨project_pack _ (polarization_sym k b d), rfl, ?_, ?_, ?_⟩
  · exact (pure_pair background (v := polarizedMode k b d) rfl).symm.trans ht
  · rw [polarizedMode_pairing hk, ← pow_two, ← pow_two, hu]
  · have h : (kernel 1).A background (polarizedMode k b d) = polarizedMode k b d :=
      kernel_traceless (polarization_trace k b d)
    have e := (kernel 1).sym background (momentumAt background volume) (polarizedMode k b d)
    rw [h, volume_push, map_smul, ht, smul_zero] at e
    exact e

#print axioms probe_value
#print axioms probe_momentum
#print axioms probe_weight
#print axioms kinetic_rescale
#print axioms polarized_unit

end ADM.Quantum.HJ.Mini
