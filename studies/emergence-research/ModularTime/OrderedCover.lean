import ModularTime.FullLine

namespace ModularTime.Epoch
open Set
noncomputable section

open Filter Topology Function Equiv
variable {L X : Type*} [TopologicalSpace L] [MetricSpace X]
  {π : L → X} {G : Subgroup (Perm L)} {a b : Perm L}

/-- The statement uses no parametric transformations or real coordinate.
The ordered cover can be the intrinsic arc order or the unfolded circle. -/
structure Cover (π : L → X) (G : Subgroup (Perm L)) : Prop where
  covers : Surjective π
  cont : Continuous π
  locally : IsLocallyInjective π
  motion : ∀ a ∈ G, Continuous (a : L → L)
  preserve : ∀ a ∈ G, ∀ s t, dist (π (a s)) (π (a t)) = dist (π s) (π t)
  transitive : ∀ x y, ∃ a ∈ G, a x = y

variable (c : Cover π G)
include c

/-- A projected orbit cannot converge upstairs without being fixed.
Local injectivity is all that is required of the sheet map here. -/
theorem Cover.stopped (u : a ∈ G) (x y : L)
    (h : Tendsto (fun n : ℕ => (a : L → L)^[n] x) atTop (𝓝 y)) : a x = x := by
  let p := fun n : ℕ => (a : L → L)^[n] x
  have e (n : ℕ) : dist (π (p (n+1))) (π (p n)) = dist (π (a x)) (π x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [p,iterate_succ_apply'] at ih ⊢
      exact (c.preserve a u _ _).trans ih
  have r : Tendsto (fun n : ℕ => p (n+1)) atTop (𝓝 y) := h.comp (tendsto_add_atTop_nat 1)
  have v : Tendsto (fun n => dist (π (p (n+1))) (π (p n))) atTop
      (𝓝 (dist (π y) (π y))) :=
    ((c.cont.tendsto _).comp r).dist ((c.cont.tendsto _).comp h)
  simp only [e,dist_self] at v
  have k : dist (π (a x)) (π x) = 0 := tendsto_nhds_unique tendsto_const_nhds v
  obtain ⟨U,o,m,i⟩ := c.locally y
  obtain ⟨n,q,w⟩ := ((r.eventually (o.eventually_mem m)).and
    (h.eventually (o.eventually_mem m))).exists
  have z : p (n+1) = p n := i q w (dist_eq_zero.mp ((e n).trans k))
  exact a.injective.iterate n z

variable [ConditionallyCompleteLinearOrder L] [OrderTopology L]

theorem Cover.steady (u : a ∈ G) (s : StrictMono a) {x : L} (v : a x = x) (y : L)
    (t : (y ≤ a y ∧ y ≤ x) ∨ (a y ≤ y ∧ x ≤ y)) : a y = y := by
  let p := fun n : ℕ => (a : L → L)^[n] y
  rcases t with ⟨l,r⟩|⟨l,r⟩
  · have mono : Monotone p := monotone_nat_of_le_succ fun n =>
      (s.iterate n).monotone l
    have bd : BddAbove (range p) := by
      refine ⟨x,?_⟩
      rintro _ ⟨n,rfl⟩
      exact ((s.iterate n).monotone r).trans_eq (iterate_fixed v n)
    exact c.stopped u y _ (tendsto_atTop_ciSup mono bd)
  have mono : Antitone p := antitone_nat_of_succ_le fun n =>
    (s.iterate n).monotone l
  have bd : BddBelow (range p) := by
    refine ⟨x,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (iterate_fixed v n).symm.trans_le ((s.iterate n).monotone r)
  exact c.stopped u y _ (tendsto_atTop_ciInf mono bd)

omit c [MetricSpace X] [OrderTopology L] [TopologicalSpace L] in
theorem plus_inv (s : StrictMono a) : StrictMono (a⁻¹ : Perm L) := by
  intro x y h
  exact s.lt_iff_lt.mp (by simpa only [Perm.apply_inv_self] using h)

/-- The increasing stabilizer of any point is trivial. -/
theorem Cover.free (u : a ∈ G) (s : StrictMono a) {x : L} (v : a x = x) :
    a = 1 := by
  ext y
  by_cases d : (y ≤ a y ∧ y ≤ x) ∨ (a y ≤ y ∧ x ≤ y)
  · exact c.steady u s v y d
  have k : a⁻¹ x = x := by rw [← v,Perm.inv_apply_self,v]
  have w : (y ≤ a⁻¹ y ∧ y ≤ x) ∨ (a⁻¹ y ≤ y ∧ x ≤ y) := by
    rw [← s.le_iff_le (a := y) (b := a⁻¹ y),← s.le_iff_le (a := a⁻¹ y) (b := y),
      Perm.apply_inv_self]
    rcases le_total y x with h|h
    · exact Or.inl ⟨le_of_not_ge fun m => d (Or.inl ⟨m,h⟩),h⟩
    exact Or.inr ⟨le_of_not_ge fun m => d (Or.inr ⟨m,h⟩),h⟩
  have e := c.steady (G.inv_mem u) (plus_inv s) k y w
  simpa only [Perm.apply_inv_self] using (congrArg a e).symm
end
end ModularTime.Epoch
