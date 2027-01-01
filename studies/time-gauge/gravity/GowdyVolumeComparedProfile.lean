import GowdyVolumeComparedBase

/-! # Stability of the limiting profile under an increasing shift

The baseline cone for the translated law is a separate hypothesis.
Its proof for physical rotors comes from their actual subtracted models. -/

noncomputable section
namespace ADM.Gowdy.VolumeCompared
open VolumeSharp VolumePack VolumeFlow VolumeEscape History
open Filter Set MeasureTheory VolumeGraph VolumeRotor VolumeTrial VolumeSubtract
open scoped Topology InnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {F : Plane → ℝ} {f : ℝ → ℝ} {D : ℝ}

private theorem volume_mono (hF : Profile D F) {a b : ℝ} (t : ℝ) (hab : a ≤ b) :
    F (t,a) ≤ F (t,b) :=
  hF.cone le_rfl (by simpa using hab)

private theorem control_side (hD : 0 ≤ D) (hF : Profile D F) (hf : Monotone f)
    (hc : ∀ {a b c d : ℝ}, a ≤ b → d ≤ c + 3/4*(b-a) →
      translated F f (b,d) ≤ translated F f (a,c)) (p q : Plane) :
    translated F f p - translated F f q ≤ modulus D p q := by
  obtain ⟨a,c⟩ := p
  obtain ⟨b,d⟩ := q
  rcases le_total a b with h|h
  · have h₁ := volume_mono hF b (show d+f a ≤ d+f b from add_le_add le_rfl (hf h))
    have h₂ := (le_abs_self _).trans (hF.control (a,c+f a) (b,d+f a))
    simp only [modulus,add_sub_add_right_eq_sub] at h₂ ⊢
    exact (sub_le_sub le_rfl h₁).trans h₂
  · have h₁ := hc h (show c ≤ c + 3/4*(a-b) by linarith)
    have h₂ := (le_abs_self _).trans (hF.control (b,c+f b) (b,d+f b))
    refine ((sub_le_sub h₁ le_rfl).trans h₂).trans ?_
    simp only [modulus,sub_self,abs_zero,zero_mul,zero_add,add_sub_add_right_eq_sub]
    exact div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _)
        (add_nonneg (by norm_num) (ceiling_pos hD _).le))) (by positivity)

theorem translated_profile (hD : 0 ≤ D) (hF : Profile D F) (hf : Monotone f)
    (hz : f 0 = 0)
    (hc : ∀ {a b c d : ℝ}, a ≤ b → d ≤ c + 3/4*(b-a) →
      translated F f (b,d) ≤ translated F f (a,c)) :
    Profile D (translated F f) := by
  refine ⟨fun p => hF.prob _,fun c => ?_,hc,fun p q => ?_,?_⟩
  · simp only [translated,hz,add_zero,hF.initial]
  · refine abs_le.mpr ⟨?_,control_side hD hF hf hc p q⟩
    have hs : modulus D q p = modulus D p q := by
      rw [modulus,modulus,abs_sub_comm q.1,abs_sub_comm q.2,add_comm |q.1|]
    have hu := control_side hD hF hf hc q p
    rw [hs] at hu
    linarith only [hu]
  · intro h w hh hw L
    have hl : f (-h) ≤ 0 := (hf (neg_nonpos.mpr hh)).trans_eq hz
    have hr : 0 ≤ f h := hz.symm.trans_le (hf hh)
    refine le_trans (add_le_add (volume_mono hF (-h) (add_le_of_nonpos_right hl))
      (sub_le_sub le_rfl (volume_mono hF h (le_add_of_nonneg_right hr)))) (hF.travel hh hw L)

theorem later (hD : 0 ≤ D) (hF : Profile D F) {b : ℝ} (hb : 0 < f b) :
    ∃ c : ℝ, F (b,c) < translated F f (b,c) := by
  obtain ⟨c,hc⟩ := VolumeLimit.proper_shift (VolumeLimit.volume_dist hF hD b) hb
  exact ⟨c-f b,by simpa only [translated,sub_add_cancel] using hc⟩

theorem earlier (hD : 0 ≤ D) (hF : Profile D F) {b : ℝ} (hb : f b < 0) :
    ∃ c : ℝ, translated F f (b,c) < F (b,c) := by
  obtain ⟨c,hc⟩ := VolumeLimit.proper_shift (VolumeLimit.volume_dist hF hD b) (neg_pos.mpr hb)
  exact ⟨c,by simpa only [translated,sub_neg_eq_add] using hc⟩

#print axioms translated_profile
#print axioms later
#print axioms earlier

end ADM.Gowdy.VolumeCompared
