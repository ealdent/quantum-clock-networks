import ConeFrontVariation

/-! # A sharp edge of the support, detected by nonzero values -/
noncomputable section
namespace ADM.Cone.KG
open Set
set_option maxHeartbeats 800000

structure RightEdge (g : ℝ → ℂ) (B : ℝ) : Prop where
  vanish : ∀ x, B < x → g x = 0
  approach : ∀ a, a < B → ∃ x, a < x ∧ g x ≠ 0

variable {g h : ℝ → ℂ} {A B C R : ℝ}

theorem RightEdge.isLUB (he : RightEdge g B) : IsLUB (Function.support g) B := by
  constructor
  · intro x hx
    exact le_of_not_gt fun k => hx (he.vanish x k)
  · intro a ha
    by_contra! k
    obtain ⟨x,hx,hg⟩ := he.approach a k
    exact (not_le.mpr hx) (ha hg)

theorem RightEdge.unique (ha : RightEdge g A) (hb : RightEdge g B) : A = B :=
  ha.isLUB.unique hb.isLUB

theorem RightEdge.of_compact (hc : HasCompactSupport g) (hne : g ≠ 0) :
    RightEdge g (sSup (Function.support g)) := by
  obtain ⟨D,hD⟩ := compact_threshold hc
  have hb : BddAbove (Function.support g) :=
    ⟨D, fun x hx => (le_abs_self x).trans (le_of_not_gt fun k => hx (hD x k))⟩
  have nonempty : (Function.support g).Nonempty := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
    exact ⟨x,hx⟩
  refine ⟨fun x hx => ?_, fun a ha => ?_⟩
  · by_contra h
    exact (not_le.mpr hx) (le_csSup hb h)
  · obtain ⟨x,hx,hax⟩ := exists_lt_of_lt_csSup nonempty ha
    exact ⟨x,hax,hx⟩

/-- An arbitrarily late nonzero value which bounds the whole remaining tail. -/
theorem RightEdge.peak (he : RightEdge g B) (hg : Continuous g) {l : ℝ} (hl : l < B) :
    ∃ a, l < a ∧ a ≤ B ∧ 0 < ‖g a‖ ∧ ∀ t, a ≤ t → ‖g t‖ ≤ ‖g a‖ := by
  obtain ⟨m,hm,hmB⟩ := exists_between hl
  obtain ⟨x,hx,hg0⟩ := he.approach m hmB
  have hxB : x ≤ B := le_of_not_gt fun h => hg0 (he.vanish x h)
  have hxm : x ∈ Icc m B := ⟨hx.le,hxB⟩
  obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hxm⟩ hg.norm.continuousOn
  have hG := (norm_pos_iff.mpr hg0).trans_le (isMaxOn_iff.mp hmax x hxm)
  refine ⟨a, hm.trans_le ha.1, ha.2, hG, fun t ht => ?_⟩
  rcases le_or_gt t B with h|h
  · exact isMaxOn_iff.mp hmax t ⟨ha.1.trans ht,h⟩
  · rw [he.vanish t h, norm_zero]
    exact hG.le

namespace Front

theorem tail_zero (he : RightEdge g B) (hA : A < B)
    (hbound : ∀ x, A ≤ x → ‖h x‖ ≤ C * ‖g x‖) (x : ℝ) (hx : B < x) : h x = 0 := by
  have h := hbound x (hA.trans hx).le
  rwa [he.vanish x hx, norm_zero, mul_zero, norm_le_zero_iff] at h

theorem series_tail_zero (v : ℝ) {P : Field} (hp : Continuous P)
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h)
    (he : RightEdge g B) (hA : A < B) (hbound : ∀ x, A ≤ x → ‖h x‖ ≤ C * ‖g x‖)
    {x y : ℝ} (hx : B < x) (hy : B < y) :
    series P (data v g h) (x,y) = 0 := by
  have hB : B < min x y := lt_min hx hy
  exact series_zero_on v hp hg hh
    (fun t ht => he.vanish t (hB.trans_le ht.1))
    (fun t ht => tail_zero he hA hbound t (hB.trans_le ht.1))
    (left_mem_uIcc (a := x) (b := y)) right_mem_uIcc

end Front

#print axioms RightEdge.unique
#print axioms RightEdge.of_compact
#print axioms RightEdge.peak
#print axioms Front.series_tail_zero
end ADM.Cone.KG
