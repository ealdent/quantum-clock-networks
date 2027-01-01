import SliceSignedTransformRows
import SliceSignedPlane

/-! # Transport of the two-direction bracket to shifted speeds -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Signed
open Endpoint (Mean q halfSq)
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable (p : Plane Ω) (l : (ℝ × ℝ) →L[ℝ] ℝ)

theorem Plane.shift_law (m : Mean Ω) (hl : p.Law m) : (p.shift l).Law m := by
  let k (x : ℝ × ℝ) := 1 - l x
  let y (x : ℝ × ℝ) := (k x)⁻¹ • x
  have hk : Continuous k := continuous_const.sub l.continuous
  have h0 : k 0 = 1 := by simp [k]
  have hy : Tendsto y (𝓝 0) (𝓝 0) := by
    have hs : ContinuousAt y 0 :=
      (hk.continuousAt.inv₀ (by rw [h0]; norm_num)).smul continuousAt_id
    simpa [ContinuousAt,show y 0 = 0 by simp [y]] using hs
  filter_upwards [hy.eventually hl,hy.eventually p.Q_pos,
    hk.continuousAt.eventually (lt_mem_nhds (show 0 < k 0 by rw [h0]; norm_num))]
    with x h hq hp v w Y Z hY hZ
  have hx : x = k x • y x := by rw [show y x = (k x)⁻¹ • x from rfl,smul_inv_smul₀ hp.ne']
  have hd := p.shift_d l hx rfl hp
  have he := p.shift_H l hx rfl hp v w
  have hYZ := h (v+l v • y x) (w+l w • y x) (k x • Y) Z (fun ξ => by
    rw [ContinuousMap.smul_apply, smul_eq_mul,hY ξ,he ξ (hq ξ),hd,
      ContinuousMap.smul_apply, smul_eq_mul]
    rw [← mul_div_assoc, mul_div_mul_left _ _ hp.ne'])
    (fun ξ => (hZ ξ).trans (he ξ (hq ξ)))
  rw [hd,map_smul,smul_eq_mul]
  rw [map_smul,smul_eq_mul] at hYZ
  linarith only [hYZ]

theorem coordinate_form {v w : ℝ × ℝ} (hi : v.1*w.2-v.2*w.1 ≠ 0) (L : ℝ) :
    ∃ g : (ℝ × ℝ) →L[ℝ] ℝ, g v = L ∧ g w = 0 := by
  let a := L/(v.1*w.2-v.2*w.1)
  refine ⟨(a*w.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ) -
    (a*w.1) • (ContinuousLinearMap.snd ℝ ℝ ℝ), ?_, ?_⟩
  · simp [a]
    field_simp
  · simp
    ring
#print axioms Plane.shift_law
#print axioms coordinate_form

end Signed

end ADM.Slice
