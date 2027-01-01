import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # Repeated readings near a nondegenerate maximum

A negative derivative of the first derivative at the stationary point
gives the required strict signs on the two sides. Every sufficiently
nearby lower value is attained on both sides in any chosen window. -/

namespace ADM.Gowdy.Cross.Turn
open Filter Set
open scoped Topology

variable {f : ℝ → ℝ} {s : ℝ}

theorem levels (hc : ContinuousAt f s) (hz : deriv f s = 0)
    (hn : deriv (deriv f) s < 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, c < f s ∧ ∀ y ∈ Ico c (f s), ∃ a b : ℝ,
      s - δ < a ∧ a < s ∧ s < b ∧ b < s + δ ∧ f a = y ∧ f b = y ∧
      0 < deriv f a ∧ deriv f b < 0 := by
  have hd := (differentiableAt_of_deriv_ne_zero hn.ne).hasDerivAt
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (gt_mem_nhds hn)
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hs)
  let w := min r δ / 2
  have hw : 0 < w := half_pos (lt_min hr hδ)
  have hwr : w < r := (half_lt_self (lt_min hr hδ)).trans_le (min_le_left _ _)
  have hwδ : w < δ := (half_lt_self (lt_min hr hδ)).trans_le (min_le_right _ _)
  have hsign (x : ℝ) (hx : x ∈ Icc (s-w) (s+w)) (hne : x ≠ s) :
      0 < deriv f x ∧ x < s ∨ deriv f x < 0 ∧ s < x := by
    have hdist : dist x s < r := by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [hx.1,hx.2]
    simpa only [slope_def_field,hz,sub_zero,div_neg_iff,sub_neg,sub_pos] using he hdist hne
  have hcont : ContinuousOn f (Icc (s-w) (s+w)) := by
    intro x hx
    by_cases h : x = s
    · subst x
      exact hc.continuousWithinAt
    have hp : deriv f x ≠ 0 := (hsign x hx h).elim (fun z => z.1.ne') (fun z => z.1.ne)
    exact (differentiableAt_of_deriv_ne_zero hp).continuousAt.continuousWithinAt
  have hl : s-w < s := sub_lt_self _ hw
  have hr' : s < s+w := lt_add_of_pos_right _ hw
  have hlc := hcont.mono (Icc_subset_Icc (le_refl _) hr'.le)
  have hrc := hcont.mono (Icc_subset_Icc hl.le (le_refl _))
  have left (x : ℝ) (hlx : s-w ≤ x) (hx : x < s) : 0 < deriv f x :=
    ((hsign x ⟨hlx,(hx.trans hr').le⟩ hx.ne).resolve_right fun h => hx.not_ge h.2.le).1
  have right (x : ℝ) (hx : s < x) (hrx : x ≤ s+w) : deriv f x < 0 :=
    ((hsign x ⟨(hl.trans hx).le,hrx⟩ hx.ne').resolve_left fun h => hx.not_ge h.2.le).1
  have hm : StrictMonoOn f (Icc (s-w) s) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hlc ?_
    rw [interior_Icc]
    exact fun x hx => left x hx.1.le hx.2
  have ha : StrictAntiOn f (Icc s (s+w)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hrc ?_
    rw [interior_Icc]
    exact fun x hx => right x hx.1 hx.2.le
  refine ⟨max (f (s-w)) (f (s+w)),max_lt
    (hm (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le) hl)
    (ha (left_mem_Icc.mpr hr'.le) (right_mem_Icc.mpr hr'.le) hr'),?_⟩
  intro y hy
  obtain ⟨a,ha',ea⟩ := intermediate_value_Icc hl.le hlc
    (show y ∈ Icc (f (s-w)) (f s) from ⟨(le_max_left _ _).trans hy.1,hy.2.le⟩)
  obtain ⟨b,hb,eb⟩ := intermediate_value_Icc' hr'.le hrc
    (show y ∈ Icc (f (s+w)) (f s) from ⟨(le_max_right _ _).trans hy.1,hy.2.le⟩)
  have hax := ha'.2.lt_of_ne fun h => hy.2.ne (ea.symm.trans (congrArg f h))
  have hbx := hb.1.lt_of_ne fun h => hy.2.ne (eb.symm.trans (congrArg f h.symm))
  exact ⟨a,b,(sub_lt_sub_left hwδ s).trans_le ha'.1,hax,hbx,
    hb.2.trans_lt (add_lt_add_of_le_of_lt le_rfl hwδ),ea,eb,left a ha'.1 hax,right b hbx hb.2⟩

theorem at_zero (h1 : Differentiable ℝ f) (hz : deriv f 0 = 0)
    (hn : deriv (deriv f) 0 < 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b : ℝ, -δ < a ∧ a < 0 ∧ 0 < b ∧ b < δ ∧ f a = f b ∧
      0 < deriv f a ∧ deriv f b < 0 := by
  obtain ⟨c,hc,he⟩ := levels (h1 0).continuousAt hz hn hδ
  obtain ⟨a,b,ha,ha',hb,hb',ea,eb,da,db⟩ := he c ⟨le_rfl,hc⟩
  rw [zero_sub] at ha
  rw [zero_add] at hb'
  exact ⟨a,b,ha,ha',hb,hb',ea.trans eb.symm,da,db⟩

#print axioms levels
#print axioms at_zero

end ADM.Gowdy.Cross.Turn
