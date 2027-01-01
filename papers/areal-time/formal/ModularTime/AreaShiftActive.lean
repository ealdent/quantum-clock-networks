import ModularTime.AreaShiftPerturb

/-! Bounds for the true supremum and infimum throughout the active range of the
price, including zero speed by a limit from the right. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter
open scoped Topology

variable {D F : ℝ → ℝ} {R h δ b u : ℝ}

theorem Approx.all_outer (a : Approx D F R h δ) (hb : 0 ≤ b) (hbd : b ≤ D 1)
    (hu : 0 < u) :
    innerValue D b u ≤ F (b/R)-b+margin R h δ := by
  rcases le_total u (D 1) with h|h
  · have hl := h.trans a.cap
    exact (inner_le _ _ hu hl).trans (a.upper hu hl hb (hbd.trans a.cap))
  exact (a.restrict hb hbd h).trans ((inner_le _ _ a.pos a.cap).trans
    (a.upper a.pos a.cap hb (hbd.trans a.cap)))

theorem Approx.upper_value (a : Approx D F R h δ) (hb : 0 ≤ b) (hbd : b ≤ D 1) :
    value D b ≤ F (b/R)-b+margin R h δ :=
  value_le fun _ hu => a.all_outer hb hbd hu

theorem Approx.offer (a : Approx D F R h δ) (hb : 0 ≤ b) (hbd : b ≤ D 1)
    (hu : 0 < u) : innerValue D b u ≤ value D b := by
  apply le_csSup _ (mem_image_of_mem _ (show u ∈ Ioi (0:ℝ) from hu))
  refine ⟨F (b/R)-b+margin R h δ,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact a.all_outer hb hbd hx

theorem Approx.active_lower (a : Approx D F R h δ) (hb : 0 < b) (hbd : b ≤ D 1) :
    F (b/R)-b-margin R h δ ≤ value D b := by
  apply le_trans _ (a.offer hb.le hbd hb)
  apply inner_ge
  intro t ht
  rw [payoff,balance_self hb]
  linarith only [a.lower hb (hbd.trans a.cap) ht]

theorem Approx.zero_lower (a : Approx D F R h δ) :
    F 0-margin R h δ ≤ value D 0 := by
  have hc : Continuous fun u : ℝ => F 0-margin R h δ-h*(u/R)-u/2 := by fun_prop
  have hl := (hc.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)).tendsto
  simp only [zero_div,mul_zero,sub_zero] at hl
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds a.radius)] with u hu hr
  have hu' : 0 < u := hu
  have hr' : u ≤ R := le_of_lt hr
  apply le_trans _ (a.offer le_rfl a.pos.le hu')
  apply inner_ge
  intro t ht
  have hf := (abs_le.mp (a.lip _ (share hu' hr') 0 (left_mem_Icc.mpr zero_le_one))).1
  rw [sub_zero,abs_of_pos (div_pos hu' a.radius)] at hf
  rw [payoff,show balance 0 u=u/2 by simp [balance]]
  linarith only [hf,a.lower hu' hr' ht]

theorem Approx.nonneg (a : Approx D F R h δ) (hb : 0 ≤ b) : 0 ≤ value D b := by
  rcases le_total b (D 1) with hl|hl
  · apply le_trans _ (a.offer hb hl a.pos)
    apply inner_ge
    intro t ht
    rw [payoff]
    exact sub_nonneg.mpr (balance_inc hb (hl.trans (a.floor _ (share a.pos ht))) a.pos ht hl)
  exact (a.inactive hl).symm.le

end ModularTime.Gowdy.HistoryReader.Shift
