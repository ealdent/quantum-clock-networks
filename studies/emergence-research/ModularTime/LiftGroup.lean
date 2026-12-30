import ModularTime.GlobalLift
import ModularTime.SquareLaw

namespace ModularTime.Epoch
open Set
noncomputable section

open Function Equiv Filter Topology Ruler
variable {X : Type*} [MetricSpace X] {f : ℝ → X} {H : Subgroup (Perm X)}
  {r : ℝ} {u : Perm X}

/-- The available symmetries upstairs are all continuous lifts with
continuous inverses. -/
def lifts (f : ℝ → X) (H : Subgroup (Perm X)) : Subgroup (Perm ℝ) where
  carrier := {a | Continuous (a : ℝ → ℝ) ∧ Continuous ((a⁻¹ : Perm ℝ) : ℝ → ℝ) ∧
    ∃ u ∈ H, ∀ x, f (a x) = u (f x)}
  one_mem' := ⟨continuous_id,by simpa only [inv_one] using
    (show Continuous ((1 : Perm ℝ) : ℝ → ℝ) from continuous_id),
    1,H.one_mem,fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨c,d,u,k,m⟩ ⟨e,l,v,n,q⟩
    refine ⟨c.comp e,?_,u*v,H.mul_mem k n,fun x => ?_⟩
    · rw [mul_inv_rev]
      exact l.comp d
    rw [Perm.mul_apply,m,q,Perm.mul_apply]
  inv_mem' := by
    rintro a ⟨c,d,u,k,m⟩
    refine ⟨d,by rwa [inv_inv],u⁻¹,H.inv_mem k,fun x => ?_⟩
    exact u.injective (by rw [Perm.apply_inv_self,← m,Perm.apply_inv_self])

theorem Windows.both (w : Windows f) (k : NoFork X) (p : Homogeneous H)
    (m : u ∈ H) (x y : ℝ) (e : f y = u (f x)) :
    ∃ a ∈ lifts f H, a x = y ∧ ∀ z, f (a z) = u (f z) := by
  obtain ⟨a,⟨c,h,q⟩,_⟩ := w.lift k ((p.isom _ m).continuous.comp w.cont)
    (x := x) (t := y) e
  have j : f x = u⁻¹ (f y) := by rw [e,Perm.inv_apply_self]
  obtain ⟨b,⟨d,l,z⟩,_⟩ := w.lift k
    ((p.isom _ (H.inv_mem m)).continuous.comp w.cont) (x := y) (t := x) j
  have i : b ∘ a = id := by
    apply (T2Space.isSeparatedMap f).eq_of_comp_eq w.locally
      (d.comp c) continuous_id _ x (by rw [comp_apply,q,z,id_eq])
    rw [← comp_assoc,l,comp_assoc,h]
    exact funext fun t => Perm.inv_apply_self u (f t)
  have v : a ∘ b = id := by
    apply (T2Space.isSeparatedMap f).eq_of_comp_eq w.locally
      (c.comp d) continuous_id _ y (by rw [comp_apply,z,q,id_eq])
    rw [← comp_assoc,h,comp_assoc,l]
    exact funext fun t => Perm.apply_inv_self u (f t)
  let s : Perm ℝ := ⟨a,b,fun t => congrFun i t,fun t => congrFun v t⟩
  exact ⟨s,⟨c,d,u,m,fun t => congrFun h t⟩,q,fun t => congrFun h t⟩

theorem Windows.cover (w : Windows f) (k : NoFork X) (p : Homogeneous H)
    (h : LinkedByPaths X) : Cover f (lifts f H) where
  covers := w.surjective k h
  cont := w.cont
  locally := w.locally
  motion _ m := m.1
  preserve := by
    rintro a ⟨_,_,u,m,r⟩ s t
    rw [r,r,(p.isom _ m).dist_eq]
  transitive := by
    intro x y
    obtain ⟨_,m,r⟩ := p.move (f x) (f y)
    obtain ⟨a,v,i,_⟩ := w.both k p m x y r.symm
    exact ⟨a,v,i⟩
end
end ModularTime.Epoch
