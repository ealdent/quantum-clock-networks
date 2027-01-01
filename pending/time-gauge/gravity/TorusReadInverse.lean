import TorusReadRamp

/-! # A globally Lipschitz decoder for the restricted clock probabilities

The infimum uses only the reference curve and the known calibration
window. An empirical frequency outside its range still has an answer.
-/
noncomputable section
namespace ADM.Quantum.TorusRead
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 950000


namespace Ramp
variable {f : ℝ → ℝ} {s r v : ℝ} (h : Ramp f s r v)

def cost (f : ℝ → ℝ) (v y u : ℝ) := u + |y - f u| / (|v|/2)

def decode (_ : Ramp f s r v) (y : ℝ) : ℝ :=
  sInf (cost f v y '' window s r)

include h

omit h in
private theorem costs_below (f : ℝ → ℝ) (s r v y : ℝ) : BddBelow (cost f v y '' window s r) := by
  refine ⟨s-r,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  unfold cost
  exact hu.1.trans (le_add_of_nonneg_right (by positivity))

theorem decode_exact {t : ℝ} (ht : t ∈ window s r) : h.decode (f t) = t := by
  have hm : 0 < |v|/2 := half_pos (abs_pos.mpr h.signal)
  apply le_antisymm
  · have e := csInf_le (costs_below f s r v (f t)) (mem_image_of_mem (cost f v (f t)) ht)
    simpa only [cost,sub_self,abs_zero,zero_div,add_zero,decode] using e
  · refine le_csInf ⟨_,mem_image_of_mem (cost f v (f t)) ht⟩ ?_
    rintro _ ⟨u,hu,rfl⟩
    have he := h.separation t ht u hu
    rw [mul_comm] at he
    have hd := (le_abs_self (t-u)).trans ((le_div_iff₀ hm).mpr he)
    unfold cost
    linarith

theorem decode_sub_le (y z : ℝ) : h.decode y - h.decode z ≤ |y-z| / (|v|/2) := by
  have hm : 0 < |v|/2 := half_pos (abs_pos.mpr h.signal)
  rw [sub_le_comm]
  refine le_csInf ⟨_,mem_image_of_mem (cost f v z) h.center⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  have he : h.decode y ≤ cost f v y u :=
    csInf_le (costs_below f s r v y) (mem_image_of_mem _ hu)
  have ha := div_le_div_of_nonneg_right (abs_sub_le y z (f u)) hm.le
  rw [add_div] at ha
  unfold cost at he ⊢
  linarith

theorem decode_bound (y z : ℝ) : |h.decode y - h.decode z| ≤ |y-z| / (|v|/2) := by
  have hb := h.decode_sub_le z y
  rw [abs_sub_comm z y] at hb
  exact abs_sub_le_iff.mpr ⟨h.decode_sub_le y z,hb⟩

theorem decode_continuous : Continuous h.decode := by
  have he : LipschitzWith ⟨(|v|/2)⁻¹,by positivity⟩ h.decode := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [Real.dist_eq,Real.dist_eq]
    simpa only [div_eq_inv_mul] using h.decode_bound y z
  exact he.continuous

theorem decode_error {t y : ℝ} (ht : t ∈ window s r) :
    |t - h.decode y| ≤ |f t - y| / (|v|/2) := by
  have he := h.decode_bound (f t) y
  rwa [h.decode_exact ht] at he

end Ramp

#print axioms Ramp.decode_exact
#print axioms Ramp.decode_continuous
#print axioms Ramp.decode_error

end ADM.Quantum.TorusRead
