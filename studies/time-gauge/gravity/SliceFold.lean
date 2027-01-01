import SliceHardyBoostProject

/-! # Positive-energy propagation of both frequency sectors on the full line -/
noncomputable section
namespace ADM.Slice.Fold
open MeasureTheory Shift
open Gowdy.Weyl (fourier phase phase_norm phase_add phase_zero W_zero)
open scoped InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1200000

/-- Orthogonal projection onto the original positive-frequency space. -/
def project : Pair.Op H :=
  Hardy.embed.toContinuousLinearMap.comp (Hardy.embed.toContinuousLinearMap†)

theorem project_eq (x : H) : project x = Hardy.embed (Hardy.lift 0 x) := by
  rw [Hardy.lift_eq_adjoint,Nat.cast_zero,W_zero]
  rfl

theorem remainder_negative (x : H) :
    ∀ᵐ r : ℝ ∂volume, 0 ≤ r → fourier (x - project x) r = 0 := by
  have h := Hardy.fourier_rejected 0 x
  rw [Nat.cast_zero,W_zero,W_zero,← project_eq] at h
  rw [h]
  filter_upwards [Hardy.discarded_ae 0 (fourier x)] with r hr hn
  rw [hr,Set.indicator_of_notMem (by simpa using not_lt.mpr hn :
      r ∉ Set.Iio (-(0:ℕ) : ℝ))]

/-- The positive component travels to the right and its orthogonal complement
travels to the left. This operator acts on the entire L² space. -/
def flow (t : ℝ) : Pair.Op H :=
  (Shift.unitary t).comp project + (Shift.unitary (-t)).comp (1 - project)

theorem flow_apply (t : ℝ) (x : H) :
    flow t x = U t (project x) + U (-t) (x - project x) := rfl

private theorem translation (t : ℝ) (x : H) :
    ⇑(fourier (U t x)) =ᵐ[volume] fun r => phase (-t*r) * fourier x r := by
  rw [Hardy.fourier_U]
  filter_upwards [Gowdy.Weyl.W_ae 0 (-t) (fourier x)] with r hr
  rw [hr,Gowdy.Weyl.action,zero_div,sub_zero]

theorem fourier_flow (t : ℝ) (x : H) :
    ⇑(fourier (flow t x)) =ᵐ[volume] fun r => phase (-t*|r|) * fourier x r := by
  have hp : project x ∈ Hardy.positive := by
    rw [project_eq]
    exact (Hardy.lift 0 x).property
  rw [flow_apply,map_add]
  have hx : fourier x = fourier (project x) + fourier (x - project x) := by
    rw [← map_add,add_sub_cancel]
  have hz := Lp.coeFn_add (fourier (project x)) (fourier (x - project x))
  rw [← hx] at hz
  filter_upwards [Lp.coeFn_add (fourier (U t (project x))) (fourier (U (-t) (x - project x))),
    translation t (project x),translation (-t) (x - project x),hz,
    (Hardy.mem_iff _).mp hp,remainder_negative x] with r ha hb hc hd he hf
  rw [ha,Pi.add_apply,hb,hc,hd,Pi.add_apply]
  rcases lt_or_ge r 0 with hn|hn
  · rw [he hn,mul_zero,zero_add,zero_add,abs_of_neg hn,neg_neg,neg_mul_neg]
  rw [hf hn,mul_zero,add_zero,add_zero,abs_of_nonneg hn]

theorem right (t : ℝ) (x : Hardy.Space) :
    flow t (Hardy.embed x) = U t (Hardy.embed x) := by
  apply fourier.injective
  apply Lp.ext
  filter_upwards [fourier_flow t (Hardy.embed x),translation t (Hardy.embed x),
    (Hardy.mem_iff (Hardy.embed x)).mp x.property] with r ha hb hc
  rw [ha,hb]
  rcases lt_or_ge r 0 with hr|hr
  · rw [hc hr,mul_zero,mul_zero]
  rw [abs_of_nonneg hr]

theorem left (t : ℝ) {x : H} (h : ∀ᵐ r : ℝ ∂volume, 0 ≤ r → fourier x r = 0) :
    flow t x = U (-t) x := by
  apply fourier.injective
  apply Lp.ext
  filter_upwards [fourier_flow t x,translation (-t) x,h] with r ha hb hc
  rw [ha,hb]
  rcases lt_or_ge r 0 with hr|hr
  · rw [abs_of_neg hr,neg_neg,neg_mul_neg]
  rw [hc hr,mul_zero,mul_zero]

theorem group : GroupLaw flow where
  joint := by
    have hp := project.continuous.comp (continuous_snd (X := ℝ) (Y := H))
    exact (U_joint.comp (continuous_fst.prodMk hp)).add
      (U_joint.comp (continuous_fst.neg.prodMk (continuous_snd.sub hp)))
  zero := ContinuousLinearMap.ext fun x => by
    rw [flow_apply,neg_zero,U_zero,U_zero,add_sub_cancel,ContinuousLinearMap.one_apply]
  add t s := ContinuousLinearMap.ext fun x => by
    rw [ContinuousLinearMap.mul_apply]
    apply fourier.injective
    apply Lp.ext
    filter_upwards [fourier_flow (t+s) x,fourier_flow t (flow s x),fourier_flow s x]
      with r ha hb hc
    rw [ha,hb,hc,← mul_assoc,← phase_add,neg_add,add_mul]
  inner t x y := by
    rw [← fourier.inner_map_map,← fourier.inner_map_map x y,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [fourier_flow t x,fourier_flow t y] with r ha hb
    rw [ha,hb,← smul_eq_mul (phase _) (fourier x r),← smul_eq_mul (phase _) (fourier y r),
      inner_smul_left,inner_smul_right,← mul_assoc,
      Complex.conj_mul',phase_norm,Complex.ofReal_one,one_pow,one_mul]

#print axioms project_eq
#print axioms fourier_flow
#print axioms right
#print axioms left
#print axioms group
end ADM.Slice.Fold
