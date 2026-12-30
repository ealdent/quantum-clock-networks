import ModularTime.ContinueLift

namespace ModularTime.Epoch
open Set
noncomputable section

open Ruler Filter Topology Function
variable {X : Type*} [MetricSpace X] {f g : ℝ → X}
  {U V : Set ℝ} {α β : ℝ → ℝ} {x t : ℝ}

def accessible (f g : ℝ → X) (x t : ℝ) : Set ℝ :=
  {y | ∃ U α, Sector f g U α ∧ x ∈ U ∧ y ∈ U ∧ α x = t}

theorem Windows.all (w : Windows f) (k : NoFork X) (c : Continuous g)
    (b : f t = g x) : ∀ y, y ∈ accessible f g x t := by
  let A := accessible f g x t
  have h : x ∈ A := by
    obtain ⟨U,_,m,v⟩ := w.nearby k c x
    obtain ⟨α,l,r⟩ := v x m t b
    exact ⟨U,α,l,m,m,r⟩
  have o : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro y ⟨U,α,l,u,v,h⟩
    exact mem_of_superset (l.opened.mem_nhds v) fun _ m => ⟨U,α,l,u,m,h⟩
  have clo : IsClosed A := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨V,e,m,v⟩ := w.nearby k c y
    refine mem_of_superset (e.mem_nhds m) ?_
    rintro a ha ⟨U,α,l,u,q,d⟩
    obtain ⟨β,p,j⟩ := v a ha (α a) (l.lift q)
    obtain ⟨γ,r,s⟩ := l.glue p w.locally q ha j.symm
    exact hy ⟨U ∪ V,γ,r,Or.inl u,Or.inr m,(s u).trans d⟩
  have eq : A = univ := IsClopen.eq_univ ⟨clo,o⟩ ⟨x,h⟩
  exact fun y => (show y ∈ A by rw [eq];exact mem_univ _)

/-- All continuous paths through a point have a unique continuous
lift once the starting representative is fixed, even for a recurrent image. -/
theorem Windows.lift (w : Windows f) (k : NoFork X) (c : Continuous g)
    (b : f t = g x) : ∃! α : ℝ → ℝ, Continuous α ∧ f ∘ α = g ∧ α x = t := by
  have h (y) : ∃ U α, Sector f g U α ∧ x ∈ U ∧ y ∈ U ∧ α x = t := w.all k c b y
  choose U α p q r s using h
  let z := fun y => α y y
  have e : f ∘ z = g := funext fun y => (p y).lift (r y)
  have l : z x = t := s x
  refine ⟨z,⟨continuous_iff_continuousAt.mpr ?_,e,l⟩,?_⟩
  · intro y
    have eq : EqOn z (α y) (U y) := by
      intro a ha
      exact (p a).same (p y) w.locally (q a) (q y) ((s a).trans (s y).symm) ⟨r a,ha⟩
    exact ((p y).cont.congr eq).continuousAt ((p y).opened.mem_nhds (r y))
  rintro β ⟨o,d,j⟩
  exact funext fun y => (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn w.locally
    (isPreconnected_iff_ordConnected.mpr (p y).convex)
    o.continuousOn (p y).cont
    (fun a ha => (congrFun d a).trans ((p y).lift ha).symm) (q y)
    (j.trans (s y).symm) (r y)

def LinkedByPaths (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b : X, ∃ v : ℝ → X, Continuous v ∧ v 0 = a ∧ v 1 = b

theorem Windows.surjective (w : Windows f) (k : NoFork X) (p : LinkedByPaths X) :
    Surjective f := by
  intro x
  obtain ⟨g,c,a,b⟩ := p (f 0) x
  obtain ⟨v,⟨_,e,_⟩,_⟩ := w.lift k c a.symm
  exact ⟨v 1,(congrFun e 1).trans b⟩
end
end ModularTime.Epoch
