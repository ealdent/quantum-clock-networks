import ModularTime.Ruler

noncomputable section
namespace ModularTime.Ruler
open Set Filter Topology Metric
variable {X Y : Type*} [MetricSpace X] {f g : ℝ → X}

/-- The fibre of a nonconstant periodic or aperiodic dial is countable. -/
theorem Dial.countable_fibre (p : Dial g) (x : X) :
    (g ⁻¹' {x}).Countable := by
  obtain ⟨d,z,small⟩ := p.gap
  have c (n : ℤ) : (g ⁻¹' {x} ∩ segment d n).Subsingleton := by
    intro a u b v
    have m : g a = x := u.1
    have l : g b = x := v.1
    exact small a b (diameter u.2 v.2) (m.trans l.symm)
  refine (countable_iUnion (fun n => (c n).countable)).mono ?_
  intro t h
  obtain ⟨n,b⟩ := tile z t
  exact mem_iUnion.mpr ⟨n,h,b⟩

variable {D : ℝ → Y}

theorem no_meeting (p : ∀ y, IsClosed (D ⁻¹' {y})) {s : Set ℝ}
    (c : IsPreconnected s) (x : Y)
    (h : ∀ t ∈ locus D ∩ s, D t ≠ x) (t : ℝ) (ts : t ∈ s) (e : D t ≠ x) :
    ∀ u ∈ s, D u ≠ x := by
  exact fun _ hu => c.subset_left_of_subset_union (p x).isOpen_compl isOpen_interior
    (disjoint_compl_left.mono_right interior_subset)
    (interior_of_misses D s x h) ⟨t,ts,e⟩ hu

/-- Sierpiński's closed-partition lemma on the real line.
No topology on the indexing set of parts is needed. -/
theorem no_switch (small : (range D).Countable)
    (p : ∀ y, IsClosed (D ⁻¹' {y})) (a b : ℝ) :
    D a = D b := by
  haveI := small.to_subtype
  have cover (s : ℝ) : ∃ y : range D, s ∈ D ⁻¹' {(y:Y)} :=
    ⟨⟨D s,mem_range_self _⟩,rfl⟩
  have z : ¬ (locus D).Nonempty := by
    intro e
    have d : IsClosed (locus D) := (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl
    obtain ⟨y,r,s,⟨t,dt,it⟩,loc⟩ :=
      restricted_cover d e (Y := fun y : range D => D ⁻¹' {(y:Y)}) (fun y => p _) cover
    apply dt
    refine mem_iUnion.mpr ⟨(y:Y),mem_interior_iff_mem_nhds.mpr ?_⟩
    refine mem_of_superset (isOpen_Ioo.mem_nhds it) (fun u hu => ?_)
    change D u = y.val
    by_contra miss
    have away : ∀ v ∈ locus D ∩ Ioo r s, D v ≠ D u :=
      fun v hv eq => miss (eq.symm.trans (loc hv))
    exact no_meeting p isPreconnected_Ioo (D u) away t it (away t ⟨dt,it⟩) u hu rfl
  by_contra q
  exact no_meeting p isPreconnected_univ (D b) (fun x hx => (z ⟨x,hx.1⟩).elim)
    a (mem_univ _) q b (mem_univ _) rfl
end ModularTime.Ruler
