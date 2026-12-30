import ModularTime.LocalOrbit

namespace ModularTime.Ruler
open Set Filter Topology Metric
noncomputable section
variable {X : Type*} [MetricSpace X] {f g : ℝ → X} {d : ℝ}

/-- A continuous path of small diameter cannot switch between
distant returns of the same clock. No global inverse is used. -/
theorem small_path (p : Dial f) (pos : 0 < d)
    (c : Continuous g) (seen : range g ⊆ range f)
    (shrink : ∀ s t, CloseDates f (2*d) (g s) (g t) → CloseDates f d (g s) (g t)) :
    ∀ s t, CloseDates f d (g s) (g t) := by
  let C := fun s => {t | CloseDates f d (g s) (g t)}
  have self (t : ℝ) : t ∈ C t := by
    obtain ⟨r,e⟩ := seen (mem_range_self t)
    exact ⟨r,r,e,e,by simp [pos.le]⟩
  have iff (s t : ℝ) : CloseDates f d (g s) (g t) ↔ C s = C t := by
    constructor
    · intro h
      ext r
      exact ⟨fun a => shrink _ _ (CloseDates.join p h.swap a),
        fun a => shrink _ _ (CloseDates.join p h a)⟩
    intro h
    exact (show t ∈ C s by rw [h];exact self t)
  have closed (A : Set ℝ) : IsClosed (C ⁻¹' {A}) := by
    by_cases u : A ∈ range C
    · obtain ⟨t,rfl⟩ := u
      obtain ⟨s,e⟩ := seen (mem_range_self t)
      have m : C ⁻¹' {C t} = g ⁻¹' (f '' Icc (s-d) (s+d)) := by
        rw [← short_set p,e]
        ext r
        exact eq_comm.trans (iff t r).symm
      rw [m]
      exact (isCompact_Icc.image p.cont).isClosed.preimage c
    have m : C ⁻¹' {A} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun t h => u ⟨t,h⟩
    rw [m]
    exact isClosed_empty
  let B (n : ℤ) := {t | g t ∈ f '' segment d n}
  have one (n : ℤ) : (C '' B n).Subsingleton := by
    rintro _ ⟨s,⟨a,l,h⟩,rfl⟩ _ ⟨t,⟨b,r,e⟩,rfl⟩
    exact (iff s t).mp ⟨a,b,h,e,diameter l r⟩
  have cnt : (range C).Countable := by
    refine (countable_iUnion fun n => (one n).countable).mono ?_
    rintro _ ⟨t,rfl⟩
    obtain ⟨a,e⟩ := seen (mem_range_self t)
    obtain ⟨n,w⟩ := tile pos a
    exact mem_iUnion.mpr ⟨n,t,⟨a,w,e⟩,rfl⟩
  exact fun s t => (iff s t).mpr (no_switch cnt closed s t)

/-- Uniform local containment for all paths. Endpoints are included. -/
theorem local_path (p : Dial f) (pos : 0 < d)
    (sep : ∀ s t, |s-t| ≤ 2*d → f s = f t → s = t)
    (c : Continuous g) (seen : range g ⊆ range f) {x : ℝ} (h : f x = g 0) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ g '' Icc 0 b ⊆ f '' Icc (x-d) (x+d) := by
  obtain ⟨ε,r,k⟩ := buffer p pos sep
  obtain ⟨a,l,u⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := 0))
    (ε/2) (by positivity)
  let b := min 1 (a/2)
  have m : 0 < b := lt_min zero_lt_one (by positivity)
  let j := fun s : ℝ => min b (max 0 s)
  have e (s : ℝ) : dist (g (j s)) (g 0) < ε/2 := by
    apply u
    rw [Real.dist_eq,sub_zero,abs_lt]
    exact ⟨by linarith [show 0 ≤ j s from le_min m.le (le_max_left 0 s)],
      by linarith [show j s ≤ a/2 from (min_le_left _ _).trans (min_le_right _ _)]⟩
  have c' : Continuous (g ∘ j) :=
    c.comp (continuous_const.min (continuous_const.max continuous_id))
  have s : range (g ∘ j) ⊆ range f := (range_comp_subset_range _ _).trans seen
  have pair := small_path p pos c' s (fun v w => k _ _
    (by change dist (g (j v)) (g (j w)) < ε
        linarith [dist_triangle_right (g (j v)) (g (j w)) (g 0),e v,e w]))
  refine ⟨b,m,min_le_left _ _,?_⟩
  rw [← short_set p,h]
  rintro _ ⟨t,⟨lt,rt⟩,rfl⟩
  simpa only [Function.comp_apply,j,max_self,min_eq_right m.le,max_eq_right lt,
    min_eq_right rt,mem_setOf_eq] using pair 0 t
end
end ModularTime.Ruler
