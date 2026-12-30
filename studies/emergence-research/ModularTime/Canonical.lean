import ModularTime.Intrinsic

namespace ModularTime.Epoch
open Set
noncomputable section

open Function Equiv Filter Topology Ruler
variable {X : Type*} [MetricSpace X] {f : ℝ → X} {H : Subgroup (Perm X)}
  {r : ℝ} {u : Perm X}

def isometries (X : Type*) [MetricSpace X] : Subgroup (Perm X) where
  carrier := {u | Isometry (u : X → X)}
  one_mem' := isometry_id
  mul_mem' := by
    intro a b h k
    change Isometry (a ∘ b)
    exact Isometry.comp h k
  inv_mem' := by
    intro a k
    change Isometry (a : X → X) at k
    refine isometry_iff_dist_eq.mpr ?_
    intro x y
    rw [← k.dist_eq (a⁻¹ x) (a⁻¹ y),Perm.apply_inv_self,Perm.apply_inv_self]

/-- The bare-metric version. There is no supplied group structure on X. -/
theorem metric_clock [Nontrivial X] :
    Geometry (isometries X) ↔ ∃ f : ℝ → X, Dial f ∧ Surjective f := by
  rw [intrinsic (H := isometries X) (fun _ h => h)]
  constructor
  · exact fun ⟨g,c⟩ => ⟨g,c.dial,c.full⟩
  rintro ⟨g,p,s⟩
  refine ⟨g,p,s,?_⟩
  intro t
  obtain ⟨v,j⟩ := s.hasRightInverse
  let u := fun a x => g (v x+a)
  have k (a x : ℝ) : u a (g x) = g (x+a) := p.slide (j (g x)) a
  have l (a : ℝ) (x : X) : u (-a) (u a x) = x := by
    obtain ⟨b,rfl⟩ := s x
    rw [k a b,k,add_neg_cancel_right]
  let w : Perm X := ⟨u t,u (-t),l t,by simpa only [neg_neg] using l (-t)⟩
  refine ⟨w,?_,fun b => (k t b).trans (congrArg g (add_comm _ _))⟩
  change Isometry (u t)
  refine isometry_iff_dist_eq.mpr ?_
  intro x y
  obtain ⟨a,rfl⟩ := s x
  obtain ⟨b,rfl⟩ := s y
  rw [k,k,p.move]

theorem same_shifts {g : ℝ → X} (p : Dial f) (q : Dial g)
    (s : Surjective f) (v : Surjective g) (u : Perm X) :
    (∃ t, Acts f u t) ↔ ∃ t, Acts g u t := by
  suffices h : ∀ {a b : ℝ → X}, Dial a → Dial b → Surjective b →
      (∃ t, Acts b u t) → ∃ t, Acts a u t from
    ⟨h q p s,h p q v⟩
  intro a b x y w d
  obtain ⟨z,l⟩ := w (a 0)
  obtain ⟨c,hc,r⟩ := ruler x y (fun _ _ => w _) 0 z l.symm
  obtain ⟨t,m⟩ := d
  refine ⟨t/c,fun α => ?_⟩
  rw [r,m,r]
  congr 1
  field_simp
  ring

/-- The translations are exactly the squares in any admissible symmetry
group, even if the clock was recovered by a different choice of coordinates. -/
theorem squares [Nontrivial X] (p : Geometry H)
    (c : Dial f) (s : Surjective f) (u : Perm X) :
    (∃ v ∈ H, v*v = u) ↔ ∃ t, Acts f u t := by
  obtain ⟨_,k,l⟩ := p.generate
  exact (l u).trans (same_shifts k.dial c k.full s u)
end
end ModularTime.Epoch
