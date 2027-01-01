import ModularTime.AreaBandConditional

/-! Conditional rigidity at the joint optimum. A pointwise excess, a superfluous
harmonic and excess angular variance are all excluded at equality. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Spectral
open Real Set MeasureTheory Marks
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {t E : Ω → ℝ} {d x r a c : ℝ}

def Forced (μ : Measure Ω) (t E : Ω → ℝ) (x r d a : ℝ) : Prop :=
  x=a ∧ r=0 ∧ (∫ w, t w^2 ∂μ)=d^2 ∧ ∀ᵐ w ∂μ, E w=price a (t w)

theorem Slice.forced (s : Slice μ t E x r d)
    (he : (∫ w, E w ∂μ) ≤ price a d)
    (hl : price a d+loss x a ≤ price x d) : Forced μ t E x r d a := by
  have hx : x=a := (loss_eq s.pos).mp (by
    linarith only [s.lower,s.extra,he,hl,loss_nonneg s.pos a])
  subst a
  have hr : r=0 := by linarith only [s.lower,s.extra,he]
  subst r
  have hm : (∫ w, t w^2 ∂μ)=d^2 := by
    apply s.moment.eq_or_lt.elim Eq.symm
    intro hh
    have hp : 0 < 4*((∫ w, t w^2 ∂μ)-d^2)/x :=
      div_pos (mul_pos (by norm_num) (sub_pos.mpr hh)) s.pos
    linarith only [s.cost,he,hp]
  refine ⟨rfl,rfl,hm,?_⟩
  have h1 : (∫ w, E w ∂μ) ≤ ∫ w, price x (t w)+0 ∂μ := by
    rw [s.base.2,hm,add_zero]
    exact he
  have hi : Integrable (fun w => E w-(price x (t w)+0)) μ := s.energy.sub s.base.1
  have hn : 0 ≤ᵐ[μ] (fun w => E w-(price x (t w)+0)) :=
    s.above.mono fun w h => sub_nonneg.mpr h
  have hz : ∀ᵐ w ∂μ, E w-(price x (t w)+0)=0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    rw [integral_sub s.energy s.base.1]
    exact sub_eq_zero.mpr (h1.antisymm (integral_mono_ae s.base.1 s.energy s.above))
  simpa only [add_zero,sub_eq_zero] using hz

theorem Slice.joint_forced (s : Slice μ t E x r d) (hd : 0 < d)
    (hc : ∀ᵐ w ∂μ, E w ≤ c)
    (he : (∫ w, E w ∂μ) ≤ price (opt π c d) d) :
    Forced μ t E x r d (opt π c d) := by
  have hl := (le_add_of_nonneg_right s.extra).trans (support_price s.reaches s.pos s.above hc)
  exact s.forced he (joint_lower s.pos hd hl)

theorem Slice.mean_forced (s : Slice μ t E x r d) (hd : 0 < d)
    (he : (∫ w, E w ∂μ) ≤ 4*d) : Forced μ t E x r d (2*d) := by
  have hp : price (2*d) d=4*d := by unfold price; field_simp; ring
  refine s.forced (by rwa [hp]) ?_
  rw [hp,exact_loss s.pos d]

end ModularTime.Gowdy.HistoryReader.Spectral
