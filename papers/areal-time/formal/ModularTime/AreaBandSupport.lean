import ModularTime.AreaBandLoss

/-! Full angular support, expressed as positive mass beyond every smaller
squared radius, forces an edge even if no probability is at the cut itself. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Spectral
open Real Set MeasureTheory Marks
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {t E : Ω → ℝ} {x b c r : ℝ}

def Reaches (μ : Measure Ω) (t : Ω → ℝ) (b : ℝ) : Prop :=
  ∀ s : ℝ, s < b^2 → 0 < μ {w | s < t w^2}

theorem edge_bound (hs : Reaches μ t b) {s : ℝ} (hh : ∀ᵐ w ∂μ, t w^2 ≤ s) :
    b^2 ≤ s := by
  by_contra! h
  apply (hs s h).ne'
  rw [ae_iff] at hh
  simpa [not_le] using hh

theorem radius_pos (hs : Reaches μ t b) (hb : 0 < b)
    (ha : ∀ᵐ w ∂μ, allowed x (t w)) : 0 < x := by
  by_contra! h
  have he : ∀ᵐ w ∂μ, t w^2 ≤ 0 := by
    filter_upwards [ha] with w hw
    rw [(hw.resolve_left h.not_gt).2]
    norm_num
  exact (sq_pos_of_pos hb).not_ge (edge_bound hs he)

theorem support_price (hs : Reaches μ t b) (hx : 0 < x)
    (hE : ∀ᵐ w ∂μ, price x (t w)+r ≤ E w)
    (hc : ∀ᵐ w ∂μ, E w ≤ c) : price x b+r ≤ c := by
  have ht : ∀ᵐ w ∂μ, t w^2 ≤ (c-r-x)*x/4 := by
    filter_upwards [hE,hc] with w h1 h2
    have h3 : price x (t w)+r ≤ c := h1.trans h2
    unfold price at h3
    field_simp at h3
    linarith only [h3]
  unfold price
  field_simp
  linarith only [edge_bound hs ht]

theorem support_peak (hs : Reaches μ t b) (hb : 0 < b) (hx : 0 < x) (hr : 0 ≤ r)
    (hE : ∀ᵐ w ∂μ, price x (t w)+r ≤ E w)
    (hc : ∀ᵐ w ∂μ, E w ≤ c) : 4*b ≤ c ∧ (c=4*b → x=2*b ∧ r=0) := by
  have hh := support_price hs hx hE hc
  have hl := price_abs (a := x) (t := b) (.inl hx)
  rw [abs_of_pos hb] at hl
  exact ⟨by linarith only [hh,hl,hr],fun he => equality_radius hb.le hx hr
    (hh.trans he.le)⟩

end ModularTime.Gowdy.HistoryReader.Spectral
