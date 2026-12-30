import ModularTime.LastContact

namespace ModularTime.Epoch
open Set
noncomputable section

open Function Equiv Filter Topology Ruler
variable {X : Type*} [MetricSpace X] {f : ℝ → X} {H : Subgroup (Perm X)}
  {r : ℝ} {u : Perm X}

structure Homogeneous (H : Subgroup (Perm X)) : Prop where
  isom : ∀ a ∈ H, Isometry (a : X → X)
  move : ∀ x y, ∃ a ∈ H, a x = y

/-- There are two possible local directions. Coordinates in the
chosen arc are only auxiliary, not presumed homogeneous. -/
structure Alignment (f : ℝ → X) (r x : ℝ) (u : Perm X) (v : ℝ → ℝ) : Prop where
  base : u (f x) = f 0
  zero : v x = 0
  view : ∀ t ∈ Icc 0 r, v t ∈ Icc (-1) 1 ∧ f (v t) = u (f t)
  order : StrictMonoOn v (Icc 0 r) ∨ StrictAntiOn v (Icc 0 r)

theorem small_interval (c : Continuous f) (i : InjOn f (Icc (-1) 1)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ s ∈ Icc 0 r, ∀ t ∈ Icc 0 r,
      dist (f s) (f t) < min (dist (f (-1)) (f 0)) (dist (f 1) (f 0)) := by
  let a := min (dist (f (-1)) (f 0)) (dist (f 1) (f 0))
  have e : 0 < a := lt_min
    (dist_pos.mpr fun h => (show (-1:ℝ) ≠ 0 by norm_num)
      (i (by simp) (by simp) h))
    (dist_pos.mpr fun h => (show (1:ℝ) ≠ 0 by norm_num)
      (i (by simp) (by simp) h))
  obtain ⟨d,l,k⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := 0))
    (a/2) (by positivity)
  let b := min 1 (d/2)
  have m (s) (h : s ∈ Icc 0 b) : dist (f s) (f 0) < a/2 := by
    apply k
    rw [Real.dist_eq,sub_zero,abs_of_nonneg h.1]
    exact h.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self l))
  refine ⟨b,lt_min zero_lt_one (half_pos l),min_le_left _ _,?_⟩
  intro s hs t ht
  exact (dist_triangle_right _ _ (f 0)).trans_lt
    ((add_lt_add (m s hs) (m t ht)).trans_eq (add_halves _))

theorem alignments (c : Continuous f) (i : InjOn f (Icc (-1) 1))
    (nf : NoFork X) (p : Homogeneous H) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ x ∈ Icc (0:ℝ) r, ∃ u ∈ H, ∃ v, Alignment f r x u v := by
  obtain ⟨b,l,r,k⟩ := small_interval c i
  refine ⟨b,l,r,?_⟩
  intro x m
  obtain ⟨u,h,e⟩ := p.move (f x) (f 0)
  have d := (p.isom _ h).continuous.comp c
  have z : (u ∘ f) x ∈ f '' Icc (-1) 1 := ⟨0,by simp,e.symm⟩
  have avoid (t) (s : t ∈ Icc 0 b) : (u ∘ f) t ≠ f (-1) ∧ (u ∘ f) t ≠ f 1 := by
    have a := k t s x m
    rw [← (p.isom _ h).dist_eq,e] at a
    exact ⟨fun g => (a.trans_le (min_le_left _ _)).ne (congrArg (dist · (f 0)) g),
      fun g => (a.trans_le (min_le_right _ _)).ne (congrArg (dist · (f 0)) g)⟩
  obtain ⟨v,t,w⟩ := recover c i d (nf.contain c i d ordConnected_Icc m z avoid)
  refine ⟨u,h,v,e,i (w x m).1 (by simp) ((w x m).2.trans e),w,
    t.strictMonoOn_of_injOn_Icc' l.le ?_⟩
  have sub := Icc_subset_Icc (show (-1:ℝ) ≤ 0 by norm_num) r
  intro a ha b hb j
  exact i (sub ha) (sub hb) (u.injective
    (((w _ ha).2.symm.trans (congrArg f j)).trans (w _ hb).2))
end
end ModularTime.Epoch
