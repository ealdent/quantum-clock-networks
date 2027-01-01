import ModularTime.AreaOrientSpread

/-! Endpoint comparison for two different maximizing profiles.
The maximum itself need not be differentiable. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Orientation
open Real Set MeasureTheory Filter Topology Level
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

structure Profiles {P : Type*} [TopologicalSpace P] (u z : P → ℝ → ℝ) (C : ℝ) : Prop where
  positive : 0 < C
  eval : ∀ s, Continuous (fun p => u p s)
  vel : ∀ s, Continuous (fun p => z p s)
  deriv : ∀ p s, HasDerivAt (u p) (z p s) s
  size : ∀ p s, |z p s| ≤ C
  turn : ∀ p s t, |arcsin (z p t/C)-arcsin (z p s/C)| ≤ 2*|t-s|
  repeat_value : ∀ p s, u p (s+π)=u p s
  repeat_speed : ∀ p s, z p (s+π)=z p s

variable {P : Type*} [TopologicalSpace P] {u z : P → ℝ → ℝ} {C s t : ℝ} {p q : P}

def Peak (u : P → ℝ → ℝ) (p : P) (s : ℝ) := ∀ q, u q s ≤ u p s

theorem Profiles.forward (h : Profiles u z C) (p : P) (hst : s ≤ t) :
    arcsin (z p s/C) ≤ arcsin (z p t/C)+2*(t-s) := by
  have hh := h.turn p s t
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hh
  linarith only [(abs_le.mp hh).1]

theorem Profiles.link (h : Profiles u z C) (hs : Peak u p s)
    (ht : Peak u q t) (hst : s < t) :
    arcsin (z p s/C)-arcsin (z q t/C) ≤ 2*(t-s) := by
  by_contra! hl
  have hh (r) (hr : r ∈ Icc s t) : z q r < z p r := by
    have hg : arcsin (z q r/C) < arcsin (z p r/C) := by
      linarith only [hl,h.forward p hr.1,h.forward q hr.2]
    by_contra! hu
    exact hg.not_ge (arcsin_le_arcsin (div_le_div_of_nonneg_right hu h.positive.le))
  have he (r) : HasDerivAt (fun x => u p x-u q x) (z p r-z q r) r :=
    (h.deriv p r).sub (h.deriv q r)
  have hi : StrictMonoOn (fun x => u p x-u q x) (Icc s t) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun x _ => (he x).continuousAt.continuousWithinAt)
      (fun x _ => (he x).hasDerivWithinAt) ?_
    exact fun x hx => sub_pos.mpr (hh x (interior_subset hx))
  have hf : u p s-u q s < u p t-u q t :=
    hi (left_mem_Icc.mpr hst.le) (right_mem_Icc.mpr hst.le) hst
  linarith only [hf,hs q,ht p]

end ModularTime.Gowdy.HistoryReader.Orientation
