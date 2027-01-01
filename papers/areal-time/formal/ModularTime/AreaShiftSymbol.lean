import ModularTime.AreaShiftBounds

/-! The actual optimized symbol, its stationary representative and uniform
lower and upper estimates. No uniqueness assumption is needed. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def symbol (t y : ℝ) := if y = 0 then t^2 else
  if y = 1 then chord t else raw t y / (y*(1-y))

variable {t a y : ℝ}

theorem symbol_int (hy : y ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    symbol t y = raw t y / (y*(1-y)) := by
  simp [symbol,hy.1.ne',hy.2.ne]

theorem stationary (hm : ∀ b, reduced t y a ≤ reduced t y b) :
    y*(t-a)=(1-y)*sin a := by
  have hd : HasDerivAt (reduced t y)
      ((1-y)*(2*sin a)+y*(2*(t-a)*(-1))) a := by
    have h1 := ((hasDerivAt_id' a).cos.const_mul 2).const_sub 2
    have h2 := ((hasDerivAt_id' a).const_sub t).pow 2
    simpa [reduced,chord,Pi.pow_def] using (h1.const_mul (1-y)).add (h2.const_mul y)
  have hl : IsLocalMin (reduced t y) a := Filter.Eventually.of_forall hm
  linarith only [hl.hasDerivAt_eq_zero hd]

theorem minimum (ht : |t| ≤ π) (hy : y ∈ Ioo (0:ℝ) 1) :
    ∃ a : ℝ, |a| ≤ π ∧ y*(t-a)=(1-y)*sin a ∧ symbol t y = action a t y ∧
      ∀ b : ℝ, symbol t y ≤ action b t y := by
  obtain ⟨a,ha,he,hm⟩ := pick ht hy
  refine ⟨a,ha,stationary hm,?_,?_⟩
  · rw [symbol_int hy,he,reduced_scale hy]
  intro b
  rw [symbol_int hy,he,← reduced_scale hy]
  exact div_le_div_of_nonneg_right (hm b) (mul_pos hy.1 (sub_pos.mpr hy.2)).le

theorem symbol_le (ht : |t| ≤ π) (hy : y ∈ Ioo (0:ℝ) 1) (b : ℝ) :
    symbol t y ≤ action b t y := by
  obtain ⟨_,_,_,_,hm⟩ := minimum ht hy
  exact hm b

theorem lower (ht : |t| ≤ π) (hy : y ∈ Icc (0:ℝ) 1) :
    chord t ≤ symbol t y := by
  rcases hy.1.eq_or_lt with e|h
  · simpa [symbol,← e] using chord_le_arc t
  rcases hy.2.eq_or_lt with e|g
  · simp [symbol,e]
  obtain ⟨a,_,_,he,_⟩ := minimum ht ⟨h,g⟩
  exact he.symm ▸ action_lo ⟨h,g⟩ t a

theorem upper (ht : |t| ≤ π) (hy : y ∈ Icc (0:ℝ) 1) :
    symbol t y ≤ t^2 := by
  rcases hy.1.eq_or_lt with e|h
  · simp [symbol,← e]
  rcases hy.2.eq_or_lt with e|g
  · simpa [symbol,e] using chord_le_arc t
  apply (symbol_le ht ⟨h,g⟩ (y*t)).trans
  have hp := sub_pos.mpr g
  unfold action
  apply le_trans (add_le_add (div_le_div_of_nonneg_right (chord_le_arc (y*t)) h.le)
    le_rfl)
  field_simp
  linarith only

end ModularTime.Gowdy.HistoryReader.Shift
