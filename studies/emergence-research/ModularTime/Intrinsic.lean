import ModularTime.LiftGroup

namespace ModularTime.Epoch
open Set
noncomputable section

open Function Equiv Filter Topology Ruler
variable {X : Type*} [MetricSpace X] {f : ℝ → X} {H : Subgroup (Perm X)}
  {r : ℝ} {u : Perm X}

/-- Static hypotheses. A witness arc can be any simple piece and can
be arbitrarily short. No compatibility with a parametrized action is
required of it. Paths and branches are tested in the given metric. -/
structure Geometry (H : Subgroup (Perm X)) : Prop where
  symmetry : Homogeneous H
  paths : LinkedByPaths X
  piece : ∃ f : ℝ → X, Continuous f ∧ InjOn f (Icc (-1) 1)
  noBranch : NoFork X

def Acts (f : ℝ → X) (u : Perm X) (t : ℝ) : Prop := ∀ s, u (f s) = f (t+s)

structure Clock (H : Subgroup (Perm X)) (f : ℝ → X) : Prop where
  dial : Dial f
  full : Surjective f
  shifts : ∀ t, ∃ u ∈ H, Acts f u t

/-- A single clock must pass the static geometry tests. -/
theorem Clock.geometry (c : Clock H f) (iso : ∀ u ∈ H, Isometry (u : X → X)) :
    Geometry H where
  symmetry := by
    refine ⟨iso,?_⟩
    intro x y
    obtain ⟨a,rfl⟩ := c.full x
    obtain ⟨b,rfl⟩ := c.full y
    obtain ⟨u,m,h⟩ := c.shifts (b-a)
    exact ⟨u,m,by simpa only [sub_add_cancel] using h a⟩
  paths := by
    intro x y
    obtain ⟨a,rfl⟩ := c.full x
    obtain ⟨b,rfl⟩ := c.full y
    exact ⟨f ∘ stretch a b,c.dial.cont.comp (by unfold stretch;fun_prop),
      by simp [stretch],by simp [stretch]⟩
  piece := by
    obtain ⟨d,l,h⟩ := c.dial.gap
    refine ⟨fun t => f ((d/2)*t),c.dial.cont.comp (continuous_const.mul continuous_id),?_⟩
    rintro a ⟨la,ha⟩ b ⟨lb,hb⟩ e
    have v : |d/2*a - d/2*b| ≤ d := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    exact mul_left_cancel₀ (half_pos l).ne' (h _ _ v e)
  noBranch := no_fork c.dial c.full

omit [MetricSpace X] in
theorem lower_square (v : Perm ℝ) (u : Perm X) (f : ℝ → X)
    (l : ∀ x, f (v x) = u (f x)) (e : ℝ → ℝ) (t : ℝ)
    (a : ∀ s, (v*v) (e s) = e (t+s)) : Acts (f ∘ e) (u*u) t := by
  intro s
  rw [comp_apply,Perm.mul_apply,← l,← l,comp_apply,← a,Perm.mul_apply]

/-- Construct a clock and identify its translations without dates. -/
theorem Geometry.generate [Nontrivial X] (geo : Geometry H) :
    ∃ f, Clock H f ∧ ∀ u : Perm X, (∃ v ∈ H, v*v = u) ↔ ∃ t, Acts f u t := by
  obtain ⟨g,c,i⟩ := geo.piece
  obtain ⟨b,a,m,j⟩ := one_step c i geo.noBranch geo.symmetry
  let π := repeatArc b a
  have w : Windows π := j.windows geo.symmetry m
  have d := w.cover geo.noBranch geo.symmetry geo.paths
  obtain ⟨e,_,dial,onto,shift,sq⟩ := d.axis 0
  refine ⟨π ∘ e,⟨dial,onto,?_⟩,?_⟩
  · intro t
    obtain ⟨v,⟨_,_,u,k,l⟩,h⟩ := shift t
    exact ⟨u,k,fun s => by simp only [comp_apply,← l,h]⟩
  intro u
  constructor
  · rintro ⟨v,q,rfl⟩
    obtain ⟨y,h⟩ := d.covers (v (π 0))
    obtain ⟨z,n,_,l⟩ := w.both geo.noBranch geo.symmetry q 0 y h
    obtain ⟨t,r⟩ := (sq (z*z)).mp ⟨z,n,rfl⟩
    exact ⟨t,lower_square z v π l e t r⟩
  rintro ⟨t,l⟩
  obtain ⟨v,n,h⟩ := shift t
  obtain ⟨z,⟨_,_,q,k,L⟩,rfl⟩ := (sq v).mpr ⟨t,h⟩
  have a := lower_square z q π L e t h
  refine ⟨q,k,?_⟩
  ext x
  obtain ⟨s,rfl⟩ := onto x
  exact (a s).trans (l s).symm

/-- Existence, with no chosen candidate trajectory or time subgroup.
A metric space's isometries may have been restricted by any extra data. -/
theorem intrinsic [Nontrivial X] (iso : ∀ u ∈ H, Isometry (u : X → X)) :
    Geometry H ↔ ∃ f, Clock H f :=
  ⟨fun g => let ⟨f,c,_⟩ := g.generate; ⟨f,c⟩,
   fun ⟨_,c⟩ => c.geometry iso⟩
end
end ModularTime.Epoch
