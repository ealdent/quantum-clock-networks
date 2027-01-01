import ModularTime.AreaReadSupport

/-! The rational profiles meet every interior price, with no
assumption that an optimizing parameter exists. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Read
open Real MeasureTheory Set
set_option maxHeartbeats 1250000

def full := √(π^2/3)

theorem full_pos : 0 < full := by unfold full; positivity

theorem full_sq : full^2 = π^2/3 := sq_sqrt (by positivity)

variable {a s : ℝ}

theorem width_lower (ha : 0 < a) : full * a^2 / (a^2+π^2) ≤ width a := by
  have hh := profile_lower ha
  have h1 : (full * a^2 / (a^2+π^2))^2 * (1/a^4) = edge a^2*(π^2/3) := by
    unfold edge
    rw [div_pow,mul_pow,full_sq]
    field_simp
  have h2 : mean a-a^2*mass a = width a^2*mass a := by
    linarith only [width_mass ha]
  rw [← h1,h2] at hh
  apply le_of_sq_le_sq _ (width_pos ha).le
  apply le_of_mul_le_mul_right _ (mass_pos ha)
  exact (mul_le_mul_of_nonneg_left (mass_upper ha) (sq_nonneg _)).trans hh

theorem width_cont : ContinuousOn width (Ioi 0) := by
  intro a ha
  change 0 < a at ha
  have hn := ha.ne'
  have hc : ContinuousAt mean a := by
    have hf : ContinuousAt (fun s : ℝ => π/s) a :=
      continuousAt_const.div continuousAt_id hn
    exact (continuous_arctan.continuousAt.comp hf).div
      (continuousAt_const.mul continuousAt_id) (mul_pos pi_pos ha).ne'
  have he : ContinuousAt edge a :=
    continuousAt_const.div ((continuousAt_id.pow 2).add continuousAt_const) (by positivity)
  have hm : ContinuousAt mass a :=
    (hc.add he).div (continuousAt_const.mul (continuousAt_id.pow 2)) (by positivity)
  exact (((hc.div hm (mass_pos ha).ne').sub (continuousAt_id.pow 2)).sqrt).continuousWithinAt

theorem exists_width (hs : s ∈ Ioo (0:ℝ) full) :
    ∃ a : ℝ, 0 < a ∧ width a = s := by
  let d := s*π^2/(full-s)
  have h0 := hs.1
  have h1 := sub_pos.mpr hs.2
  have hd : 0 ≤ d := by unfold d; positivity
  let b := s+√d
  have hb : s ≤ b := le_add_of_nonneg_right (sqrt_nonneg _)
  have h2 : d ≤ b^2 := (sq_sqrt hd).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_left h0.le) _)
  have h3 := (div_le_iff₀ h1).mp h2
  have hu : s ≤ width b := by
    apply le_trans _ (width_lower (h0.trans_le hb))
    apply (le_div_iff₀ (by have hp := h0.trans_le hb; positivity)).mpr
    linarith only [h3]
  have hc := width_cont.mono (show Icc s b ⊆ Ioi 0 from fun x hx => h0.trans_le hx.1)
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hb hc (show s ∈ Icc (width s) (width b)
    from ⟨(width_lt h0).le,hu⟩)
  exact ⟨a,h0.trans_le ha.1,he⟩

end ModularTime.Gowdy.HistoryReader.Read
