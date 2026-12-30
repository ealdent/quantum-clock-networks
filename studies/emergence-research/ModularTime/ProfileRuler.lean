import ModularTime.Sheets

noncomputable section
namespace ModularTime.Ruler
open Set Filter Topology Metric
variable {X Y : Type*} [MetricSpace X] {f g : ℝ → X}

variable [TopologicalSpace Y] [T2Space Y] {F G : ℝ → Y}

/-- A coarse profile can miss entire laps. Its ruler nevertheless
lifts to every continuous refinement whose equalities persist under
shifts. Continuity is only needed in the topology of pointwise tests. -/
theorem refine_dial (p : Dial f) (q : Dial g)
    (u : Continuous F) (v : Continuous G)
    (seen : range F ⊆ range G)
    (part : ∀ t s, F t = G s → f t = g s)
    (slide : ∀ a b r, G a = G b → G (a+r) = G (b+r))
    (x y : ℝ) (e : F x = G y) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ t, F t = G (y+c*(t-x)) := by
  choose σ h using fun t => (show ∃ s, G s = F t from seen (mem_range_self t))
  have all : range f ⊆ range g := by
    rintro _ ⟨t,rfl⟩
    exact ⟨σ t,(part _ _ (h t).symm).symm⟩
  obtain ⟨c,a,r⟩ := ruler p q all x y (part _ _ e)
  let w := fun t => y+c*(t-x)
  let d := fun t => σ t-w t
  let D := fun t => G (d t)
  have count : (range D).Countable := by
    refine ((q.countable_fibre (g 0)).image G).mono ?_
    rintro _ ⟨t,rfl⟩
    refine ⟨d t,(q.period (σ t) (w t)).mp ?_,rfl⟩
    exact (part _ _ (h t).symm).symm.trans (r t)
  have law (t b : ℝ) : D t = G b ↔ F t = G (b+w t) := by
    constructor
    · intro k
      have z := slide (d t) b (w t) k
      simpa only [d,sub_add_cancel,h] using z
    intro k
    have z := slide (σ t) (b+w t) (-w t) ((h t).trans k)
    rw [add_neg_cancel_right] at z
    exact z
  have closed (z : Y) : IsClosed (D ⁻¹' {z}) := by
    by_cases k : z ∈ range G
    · obtain ⟨b,rfl⟩ := k
      have fe : D ⁻¹' {G b} = {t | F t = G (b+w t)} := Set.ext fun t => law t b
      rw [fe]
      exact isClosed_eq u (v.comp (by unfold w; fun_prop : Continuous (fun t => b+w t)))
    have fe : D ⁻¹' {z} = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun t ne => k ⟨d t,ne⟩)
    rw [fe]
    exact isClosed_empty
  have ref : D x = G 0 := (law x 0).mpr (by simpa [w] using e)
  refine ⟨c,a,fun t => ?_⟩
  simpa only [zero_add,w] using (law t 0).mp ((no_switch count closed t x).trans ref)
end ModularTime.Ruler
