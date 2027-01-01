import ModularTime.AreaChordDerivative

/-! The chord ratio has a unique minimizer over the open arc. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.DiskChord
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {d t : ℝ}

theorem left_ratio (c : Cost) (hd : d ∈ arc) :
    StrictAntiOn (ratio c d) (Ioc 0 d) := by
  have hh : Ioc 0 d ⊆ arc := fun _ h => ⟨h.1,h.2.trans_lt hd.2⟩
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc _ _)
    (fun _ h => (ratio_deriv c d (hh h)).continuousAt.continuousWithinAt)
    (fun _ h => (ratio_deriv c d (hh (interior_subset h))).hasDerivWithinAt) ?_
  intro x hx
  have hi := hh (interior_subset hx)
  rw [interior_Ioc] at hx
  exact div_neg_of_neg_of_pos (sub_neg.mpr (slope_anti c hi hd hx.2)) (gap_pos hi)

theorem right_ratio (c : Cost) (hd : d ∈ arc) :
    StrictMonoOn (ratio c d) (Ico d (2*π)) := by
  have hh : Ico d (2*π) ⊆ arc := fun _ h => ⟨hd.1.trans_le h.1,h.2⟩
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico _ _)
    (fun _ h => (ratio_deriv c d (hh h)).continuousAt.continuousWithinAt)
    (fun _ h => (ratio_deriv c d (hh (interior_subset h))).hasDerivWithinAt) ?_
  intro x hx
  have hi := hh (interior_subset hx)
  rw [interior_Ico] at hx
  exact div_pos (sub_pos.mpr (slope_anti c hd hi hx.1)) (gap_pos hi)

theorem strict_ratio (c : Cost) (hd : d ∈ arc) (ht : t ∈ arc) (hne : t ≠ d) :
    ratio c d d < ratio c d t := by
  rcases hne.lt_or_gt with h|h
  · exact left_ratio c hd ⟨ht.1,h.le⟩ ⟨hd.1,le_rfl⟩ h
  exact right_ratio c hd ⟨le_rfl,hd.2⟩ ⟨h.le,ht.2⟩ h

theorem arc_strict (c : Cost) (hd : d ∈ arc) (ht : t ∈ arc) (hne : t ≠ d) :
    support c d t < c.f t := by
  have h := strict_ratio c hd ht hne
  unfold support
  exact lt_sub_iff_add_lt.mp ((lt_div_iff₀ (gap_pos ht)).mp h)

theorem contact (c : Cost) (hd : d ∈ arc) :
    support c d d = c.f d := by
  rw [support,ratio,div_mul_cancel₀ _ (gap_pos hd).ne',sub_add_cancel]

theorem at_zero (c : Cost) (d : ℝ) : support c d 0 = c.f 0 := by
  simp [support,c.zero]

end ModularTime.Gowdy.HistoryReader.DiskChord
