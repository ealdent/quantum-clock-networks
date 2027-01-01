import GowdyVolumeSequenceBase
import GowdyVolumeSubtractRelative

/-! # Scalar probes supported in a fixed-width band about an arbitrary carrier -/
noncomputable section
namespace ADM.Gowdy.VolumeBandTest
open History MeasureTheory Set ArealWindow
open ArealFourier (tensor tensor_ae tensor_norm tensor_sub)
open VolumeSequence (encode)
open VolumeSubtract (run run_ae)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

def InBand (s r : ℝ) (f : Weyl.H) : Prop :=
  ∀ᵐ k : ℝ, k ∉ Icc (s-r) (s+r) → f k = 0

variable {s r R : ℝ} {f : Weyl.H}

theorem InBand.mono (hf : InBand s r f) (h : r ≤ R) : InBand s R f := by
  filter_upwards [hf] with k hk
  intro he
  exact hk fun hc => he ⟨(sub_le_sub_left h s).trans hc.1,
    hc.2.trans (add_le_add_left h s)⟩

theorem InBand.modulate (hf : InBand s r f) (d : ℝ) : InBand s r (Weyl.W 0 d f) := by
  filter_upwards [hf,Weyl.W_ae 0 d f] with k hk hw
  intro he
  rw [hw,Weyl.action,sub_zero,hk he,mul_zero]

theorem InBand.smul (hf : InBand s r f) (c : ℂ) : InBand s r (c • f) := by
  filter_upwards [hf,Lp.coeFn_smul c f] with k hk hw
  intro he
  rw [hw,Pi.smul_apply,hk he,smul_zero]

theorem InBand.reciprocal (hf : InBand s r f) (q : ℝ) : InBand s r (run q f) := by
  filter_upwards [hf,run_ae q f] with k hk hw
  intro he
  rw [hw,hk he,smul_zero]

theorem InBand.translate (hf : InBand 0 r f) (a : ℝ) : InBand a r (shift a f) := by
  have ht : ∀ᵐ k : ℝ, k-a ∉ Icc (0-r) (0+r) → f (k-a) = 0 :=
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae hf
  filter_upwards [ht,shift_ae a f] with k hk hw
  intro he
  rw [hw]
  apply hk
  rintro ⟨hl,hu⟩
  exact he ⟨by linarith, by linarith⟩

private theorem normalize (z : Weyl.H) (hz : 0 < ‖z‖) :
    let w := (‖z‖ : ℂ)⁻¹ • z
    ‖w‖ = 1 ∧ ‖w-z‖ = |1-‖z‖| := by
  intro w
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,inv_mul_cancel₀ hz.ne']
  have he : w-z = ((1-‖z‖:ℝ):ℂ) • w := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
    unfold w
    rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hz.ne'),one_smul]
  exact ⟨hw,by rw [he,norm_smul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs]⟩

/-- A normalized, centered scalar truncation. -/
theorem truncate (g : Weyl.H) (hg : ‖g‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ z : Weyl.H, ‖z‖ = 1 ∧ InBand 0 R z ∧ ‖z-g‖ < ε := by
  obtain ⟨R,hR,h⟩ := compact_tail (E := ℂ) (isCompact_singleton (x := g))
    (lt_min zero_lt_one (half_pos hε))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (h g (mem_singleton g))
  let z := g - event (lastEvent R) g
  have hz : 0 < ‖z‖ := by
    exact lt_of_lt_of_le (by linarith : 0 < ‖g‖ - ‖event (lastEvent R) g‖)
      (norm_sub_norm_le _ _)
  have hb : InBand 0 R z := by
    filter_upwards [Lp.coeFn_sub g (event (lastEvent R) g),event_ae (lastEvent R) g]
      with k hk he
    intro ho
    have ha : R ≤ |k| := by
      by_contra! hlt
      obtain ⟨hl,hu⟩ := abs_lt.mp hlt
      exact ho ⟨by linarith,by linarith⟩
    unfold z
    rw [hk,Pi.sub_apply,he,indicator_of_mem (show k ∈ {k : ℝ | R ≤ |k|} from ha),sub_self]
  obtain ⟨hw,he⟩ := normalize z hz
  refine ⟨R,hR,_,hw,hb.smul _,?_⟩
  have hd : ‖g-z‖ < ε/2 := by unfold z; rwa [sub_sub_cancel]
  have hu := abs_norm_sub_norm_le g z
  rw [hg] at hu
  refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ z g) ?_
  rw [he,norm_sub_rev z g]
  linarith only [hu,hd]

#print axioms InBand
#print axioms InBand.mono
#print axioms InBand.modulate
#print axioms InBand.smul
#print axioms InBand.reciprocal
#print axioms InBand.translate
#print axioms truncate

end ADM.Gowdy.VolumeBandTest
