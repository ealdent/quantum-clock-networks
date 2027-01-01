import ChernVariation
import ChernShift
import ChernWeyl
import ChernTop

/-! # Chern–Simons as an integrated metric observable

This computes the actual field derivative. Invariance under infinitesimal
shifts and orthogonality to all matter-volume labels follow from it. -/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler HJ ADM.Chern
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1100000

theorem derivative (z : Q) {T : Tensor R} (ht : Sym T) (r : R) :
    pairing (region.mom z label) (pack (both (g z).q T,r)) =
      2 * avg (response chart (g z).G ((g z).change T)) := by
  let v := pack (both (g z).q T,r)
  let P := region.prolong z v
  have hq : P.tensor metric.q = jetT (g z).q (both (g z).q T) := by
    funext i j
    simp only [P,v,Prolong.tensor,Region.prolong_apply,read_q,velocity_q,jetT,
      project_pack (both (g z).q T,r) (both_sym _ ht),unpack_pack]
  have hb := P.inverse_j metric (g z) hq (read_b z)
  have e := Variation.density_j P (P.connection_j metric (g z) ht hq hb)
  change region.velocity z label v = _ at e
  rw [← region.euler,e,Variation.average_rate]

theorem conformal (z : Q) (f r : R) :
    pairing (region.mom z label) (pack (f • (g z).q,r)) = 0 := by
  have h : Sym (f • (g z).b) := by
    intro i j
    simp only [Pi.smul_apply,(g z).sb i j]
  have e := derivative z h r
  rw [both_mul,(g z).lower_inverse,response_weyl,map_zero,mul_zero] at e
  exact e

theorem transport_zero (z : Q) (X : Vec R) :
    pairing (region.mom z label) (pack (Symbol.v (g z) (phi z) X)) = 0 := by
  have e := derivative z ((g z).shiftT_sym X) (chart.dir X (phi z))
  rw [Metric.lower_shift,response_shift,mul_zero] at e
  exact e

theorem weight_zero : Weight.Eigen label 0 := by
  rw [Weight.Eigen,zero_smul,scaleAt_label]
  apply Subtype.ext
  funext z
  rw [ofLabel_eval,metricDilation.value,dilation_X]
  simpa only [one_smul] using conformal z 1 0

theorem tangent_zero (X : Vec R) : ofLabel ((tangent X).S label) = 0 := by
  apply Subtype.ext
  funext z
  rw [ofLabel_eval,(tangent X).value,tangent_X]
  exact transport_zero z X

theorem deform_zero (N M : R) : ofLabel ((deform N M).S label) = 0 := by
  apply Subtype.ext
  funext z
  rw [ofLabel_eval,(deform N M).value,deform_X]
  exact transport_zero z _

theorem top_zero (N : R) {a : L} (ha : Top a) :
    pairAt N (ofLabel label) (ofLabel a) = 0 := by
  apply Subtype.ext
  funext z
  rw [pairAt_eval,momentumAt_label,momentumAt_label,normal_A]
  obtain ⟨f,r,e⟩ := kernel_formula N z ha
  change pairing (region.mom z label) ((kernel N).A z (region.mom z a)) = 0
  rw [e,conformal]

#print axioms derivative
#print axioms conformal
#print axioms transport_zero
#print axioms weight_zero
#print axioms tangent_zero
#print axioms deform_zero
#print axioms top_zero
end ADM.Quantum.Chern
