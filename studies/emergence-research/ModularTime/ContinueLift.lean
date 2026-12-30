import ModularTime.Windows

namespace ModularTime.Epoch
open Set
noncomputable section

open Ruler Filter Topology Function
variable {X : Type*} [MetricSpace X] {f g : ℝ → X}
  {U V : Set ℝ} {α β : ℝ → ℝ} {x t : ℝ}

structure Sector (f g : ℝ → X) (U : Set ℝ) (α : ℝ → ℝ) : Prop where
  opened : IsOpen U
  convex : U.OrdConnected
  cont : ContinuousOn α U
  lift : EqOn (f ∘ α) g U

/-- A path segment small enough for *all* its possible starting sheets. -/
theorem Windows.nearby (w : Windows f) (k : NoFork X) (c : Continuous g) (x : ℝ) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ t, f t = g y →
      ∃ α, Sector f g U α ∧ α y = t := by
  obtain ⟨d,l,s⟩ := w.size
  obtain ⟨r,p,q⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := x))
    (d/2) (half_pos l)
  let A := Ioo (x-r) (x+r)
  have small (u) (h : u ∈ A) : dist (g u) (g x) < d/2 := by
    apply q
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  refine ⟨A,isOpen_Ioo,⟨by linarith,by linarith⟩,?_⟩
  intro y hy t e
  obtain ⟨a,b,v,i,m,n⟩ := s t
  have z : g y ∈ f '' Icc a b := ⟨t,Ioo_subset_Icc_self v,e⟩
  have miss (u) (hu : u ∈ A) : g u ≠ f a ∧ g u ≠ f b := by
    have h : dist (f t) (g u) < d := by
      rw [e]
      exact (dist_triangle_right _ _ (g x)).trans_lt
        ((add_lt_add (small _ hy) (small _ hu)).trans_eq (add_halves _))
    exact ⟨fun j => m.not_gt (j ▸ h),fun j => n.not_gt (j ▸ h)⟩
  have r := k.contain w.cont i c ordConnected_Ioo hy z miss
  obtain ⟨α,d,a⟩ := recover w.cont i c r
  exact ⟨α,⟨isOpen_Ioo,ordConnected_Ioo,d,fun v h => (a v h).2⟩,
    i (a _ hy).1 (Ioo_subset_Icc_self v) ((a _ hy).2.trans e.symm)⟩

omit [MetricSpace X] in
theorem Sector.same (p : Sector f g U α) (q : Sector f g V β)
    (i : IsLocallyInjective f) (u : x ∈ U) (v : x ∈ V) (h : α x = β x) :
    EqOn α β (U ∩ V) := by
  have c := isPreconnected_iff_ordConnected.mpr (p.convex.inter q.convex)
  exact (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn i c
    (p.cont.mono inter_subset_left) (q.cont.mono inter_subset_right)
    (fun _ z => (p.lift z.1).trans (q.lift z.2).symm) (show x ∈ U ∩ V from ⟨u,v⟩) h

omit [MetricSpace X] in
theorem Sector.glue (p : Sector f g U α) (q : Sector f g V β)
    (i : IsLocallyInjective f) (u : x ∈ U) (v : x ∈ V) (h : α x = β x) :
    ∃ γ, Sector f g (U ∪ V) γ ∧ EqOn γ α U := by
  classical
  let γ := U.piecewise α β
  have l : EqOn γ α U := fun _ w => piecewise_eq_of_mem _ _ _ w
  have r : EqOn γ β V := by
    intro t ht
    by_cases ht' : t ∈ U
    · exact (l ht').trans (p.same q i u v h ⟨ht',ht⟩)
    exact piecewise_eq_of_notMem _ _ _ ht'
  have co := IsPreconnected.union x u v
    (isPreconnected_iff_ordConnected.mpr p.convex) (isPreconnected_iff_ordConnected.mpr q.convex)
  refine ⟨γ,⟨p.opened.union q.opened,co.ordConnected,(p.cont.congr l).union_of_isOpen
    (q.cont.congr r) p.opened q.opened,?_⟩,l⟩
  rintro t (ht|ht)
  · exact (congrArg f (l ht)).trans (p.lift ht)
  exact (congrArg f (r ht)).trans (q.lift ht)
end
end ModularTime.Epoch
