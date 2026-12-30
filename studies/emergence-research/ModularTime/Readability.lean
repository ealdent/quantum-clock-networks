import ModularTime.Ruler

/-! Continuity may be replaced by a measurable finite-resolution
condition. At every positive resolution some set of positive
Lebesgue measure fits within that tolerance. -/
namespace ModularTime.Ruler
open Set Filter Topology Metric
noncomputable section
variable {X : Type*} [MetricSpace X] {f g : ℝ → X}

open MeasureTheory
open scoped Pointwise

def readable (f : ℝ → X) := ∀ ε : ℝ, 0 < ε →
  ∃ S : Set ℝ, MeasurableSet S ∧ 0 < volume S ∧ ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) < ε

theorem bins (h : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ → Set ℝ,
    (∀ i, MeasurableSet (B i)) ∧ (⋃ i, B i) = univ ∧
    ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, dist (f x) (f y) < ε) : readable f := by
  intro ε p
  obtain ⟨B,m,c,d⟩ := h ε p
  have v : ∃ i, volume (B i) ≠ 0 := by
    by_contra! zero
    have k := measure_iUnion_null zero
    rw [c,Real.volume_univ] at k
    exact ENNReal.top_ne_zero k
  obtain ⟨i,l⟩ := v
  exact ⟨B i,m i,pos_of_ne_zero l,d i⟩

theorem readable_iff (h : ∀ t s r, dist (f (t+r)) (f (s+r)) = dist (f t) (f s)) :
    readable f ↔ Continuous f := by
  constructor
  · intro v
    apply continuous_iff_continuousAt.mpr
    intro t
    apply Metric.continuousAt_iff.mpr
    intro ε p
    obtain ⟨S,m,n,k⟩ := v ε p
    obtain ⟨δ,e,l⟩ := Metric.mem_nhds_iff.mp
      (Measure.sub_mem_nhds_zero_of_addHaar_pos volume S m n)
    refine ⟨δ,e,fun x a => ?_⟩
    obtain ⟨u,b,w,j,q⟩ := mem_sub.mp (l (show x-t ∈ ball 0 δ by
      rwa [mem_ball,Real.dist_eq,sub_zero,← Real.dist_eq]))
    rw [← h x t (-t),add_neg_cancel,← sub_eq_add_neg,← q,
      ← h _ _ w,sub_add_cancel,zero_add]
    exact k _ b _ j
  intro c ε p
  have F : Continuous (fun t => dist (f t) (f 0)) := c.dist continuous_const
  let S := {t | dist (f t) (f 0) < ε/2}
  have o : IsOpen S := isOpen_lt F continuous_const
  refine ⟨S,o.measurableSet,o.measure_pos volume ⟨0,by simp [S,p]⟩,?_⟩
  intro x a y b
  change dist (f x) (f 0) < ε/2 at a
  change dist (f y) (f 0) < ε/2 at b
  linarith [dist_triangle_right (f x) (f y) (f 0)]

/-- The whole point set and distances, with arbitrary choices of
admissible real parameters. Both may have close returns. -/
theorem identify (rf : readable f) (rg : readable g)
    (hf : ∀ t s r, dist (f (t+r)) (f (s+r)) = dist (f t) (f s))
    (hg : ∀ t s r, dist (g (t+r)) (g (s+r)) = dist (g t) (g s))
    (n : ∃ x, f x ≠ f 0) (seen : range f ⊆ range g) :
    ∃ c b : ℝ, c ≠ 0 ∧ ∀ t, f t = g (b+c*t) := by
  obtain ⟨y,h⟩ := seen (mem_range_self 0)
  have l : ∃ x, g x ≠ g 0 := by
    by_contra! e
    obtain ⟨x,k⟩ := n
    obtain ⟨z,s⟩ := seen (mem_range_self x)
    exact k (s.symm.trans ((e z).trans ((e y).symm.trans h)))
  obtain ⟨c,m,w⟩ := ruler ⟨(readable_iff hf).mp rf,hf,n⟩
    ⟨(readable_iff hg).mp rg,hg,l⟩ seen 0 y h.symm
  exact ⟨c,y,m,fun t => by simpa only [sub_zero] using w t⟩

end
end ModularTime.Ruler
