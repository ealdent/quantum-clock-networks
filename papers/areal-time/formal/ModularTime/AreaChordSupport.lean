import ModularTime.AreaChordMinimum

/-! Global minorant on nonnegative excitation, with the exact contact set. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.DiskChord
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {d t : ℝ}

theorem arc_le (c : Cost) (hd : d ∈ arc) (ht : t ∈ Ico (0:ℝ) (2*π)) :
    support c d t ≤ c.f t := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,at_zero]
  by_cases he : t = d
  · rw [he,contact c hd]
  exact (arc_strict c hd ⟨h,ht.2⟩ he).le

theorem strict_else (c : Cost) (hd : d ∈ arc) (ht : 0 < t) (hne : t ≠ d) :
    support c d t < c.f t := by
  rcases lt_or_ge t (2*π) with h|h
  · exact arc_strict c hd ⟨ht,h⟩ hne
  have hp : 0 < 2*π := by positivity
  have hh := toIcoMod_mem_Ico' hp t
  have hx := c.inc (mem_Ici.mpr hh.1) (mem_Ici.mpr ht.le) (hh.2.trans_le h)
  have hl := (arc_le c hd hh).trans_lt hx
  rw [support,← self_sub_toIcoDiv_zsmul hp,
    Real.cos_periodic.sub_zsmul_eq,Real.sin_periodic.sub_zsmul_eq] at hl
  exact hl

theorem bound (c : Cost) (hd : d ∈ arc) (ht : 0 ≤ t) :
    support c d t ≤ c.f t := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,at_zero]
  by_cases he : t = d
  · rw [he,contact c hd]
  exact (strict_else c hd h he).le

theorem equality (c : Cost) (hd : d ∈ arc) (ht : 0 ≤ t) :
    support c d t = c.f t ↔ t=0 ∨ t=d := by
  constructor
  · intro he
    rcases ht.eq_or_lt with h|h
    · exact Or.inl h.symm
    exact Or.inr (by_contra fun hne => (strict_else c hd h hne).ne he)
  rintro (rfl|rfl)
  · exact at_zero _ _
  exact contact _ hd

end ModularTime.Gowdy.HistoryReader.DiskChord
