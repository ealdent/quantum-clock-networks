import Formal.ClockTags

/-!
Each component embeds in a graph made of receipt tags alone. For the
blank component this is an isomorphism preserving each flip label.
It works simultaneously for arbitrary local response tables.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

abbrev Block (f : Policy G B) (D : Finset V) (q : Word G B) :=
  {x : Word G B // Grow f D q x}

abbrev Clean (f : Policy G B) (D : Finset V) := Block f D (blank G B)
abbrev Diagram (G : SimpleGraph V) (D : Finset V) := Clean (fixed G) D

instance block_nonempty (f : Policy G B) (D : Finset V) (q : Word G B) :
    Nonempty (Block f D q) := ⟨⟨q,.start⟩⟩

variable {f : Policy G B} {D : Finset V} {q x y : Word G B} {i j : V}

theorem Grow.cites (p : Grow f D (blank G B) x) (h : sees x i j) : x j ≠ none := by
  induction p with
  | start => exact (sees_active h rfl).elim
  | @add y k _ _ a ih =>
    by_cases n : j = k
    · subst k; exact written f y j
    rw [write_ne _ _ n]
    by_cases e : i = k
    · subst k; exact ((sees_write _ _ _ _).mp h).2
    exact ih (by unfold sees at *; rwa [slot_stable _ _ e] at h)

theorem Grow.ready_iff (p : Grow f D (blank G B) x) : ready x i ↔ x i = none :=
  ⟨fun a => a.1, fun a => ⟨a, fun _ => by by_contra n; exact p.cites n a⟩⟩

theorem Grow.tags_onto (f : Policy G B) {t : Tags G}
    (p : Grow (fixed G) D (blank G Unit) t) :
    ∃ x, Grow f D (blank G B) x ∧ tags D x = t := by
  induction p with
  | start => exact ⟨_,.start,tags_blank _ _ _⟩
  | @add u j _ hj a ih =>
    obtain ⟨x,r,rfl⟩ := ih
    have b : ready x j := r.ready_iff.mpr (by
      by_contra n
      exact (tags_on _ _ _).mpr ⟨hj,n⟩ a.1)
    exact ⟨_,r.add hj b,tags_write _ _ hj⟩

theorem Grow.flip_in (p : Grow f D q x) (r : Grow f D q y)
    (h : Flip f i x y) : i ∈ D := by
  by_contra k
  exact h.different ((p.outside k).trans (r.outside k).symm)

theorem Grow.flip_live [Fintype V] (p : Grow f D q x) (r : Grow f D q y)
    (h : Flip f i x y) : i ∈ D \ active q := by
  refine mem_sdiff.mpr ⟨p.flip_in r h,fun k => ?_⟩
  have a := mem_active.mp k
  exact h.different ((p.fixes a).trans (r.fixes a).symm)

section Finite
variable [Fintype V]

def project (f : Policy G B) (D : Finset V) (q : Word G B) :
    Block f D q ↪ Diagram G (D \ active q) where
  toFun x := ⟨_,x.property.projects⟩
  inj' := fun x y e => Subtype.ext (x.property.tags_injective y.property (congrArg Subtype.val e))

theorem project_flip (x y : Block f D q) (h : Flip f i x.val y.val) :
    Flip (fixed G) i (project f D q x).val (project f D q y).val := by
  have k := x.property.flip_live y.property h
  exact h.imp (fun m => tags_move m k) (fun m => tags_move m k)

theorem Grow.clean_tags (p : Grow f D (blank G B) x) :
    Grow (fixed G) D (blank G Unit) (tags D x) := by
  simpa only [active_blank,sdiff_empty] using p.projects

theorem Grow.unique_tags (p : Grow f D (blank G B) x) (r : Grow f D (blank G B) y)
    (h : tags D x = tags D y) : x = y :=
  p.tags_injective r (by simpa only [active_blank,sdiff_empty] using h)

def forget (f : Policy G B) (D : Finset V) : Clean f D ≃ Diagram G D :=
  Equiv.ofBijective (fun x => ⟨_,x.property.clean_tags⟩) (by
    constructor
    · intro x y h; exact Subtype.ext (x.property.unique_tags y.property (congrArg Subtype.val h))
    · intro t
      obtain ⟨x,r,h⟩ := t.property.tags_onto f
      exact ⟨⟨x,r⟩,Subtype.ext h⟩)

theorem forget_val (x : Clean f D) : (forget f D x).val = tags D x.val := rfl

theorem forget_on (x : Clean f D) (i : V) :
    (forget f D x).val i ≠ none ↔ x.val i ≠ none := by
  rw [forget_val,tags_on]
  exact ⟨And.right,fun h => ⟨x.property.active_le (mem_active.mpr h),h⟩⟩

theorem forget_sees (x : Clean f D) (i j : V) :
    sees (forget f D x).val i j ↔ sees x.val i j := by
  rw [forget_val,tags_sees]
  exact ⟨fun h => h.2.2,fun h => ⟨x.property.active_le (mem_active.mpr (sees_active h)),
    x.property.active_le (mem_active.mpr (x.property.cites h)),h⟩⟩

theorem forget_move (x y : Clean f D) :
    Move (fixed G) i (forget f D x).val (forget f D y).val ↔ Move f i x.val y.val := by
  constructor
  · intro h
    have hi := (forget f D x).property.flip_in (forget f D y).property (Or.inl h)
    have r : ready x.val i := x.property.ready_iff.mpr (by
      by_contra n; exact (forget_on x i).mpr n h.1.1)
    exact ⟨r,(x.property.add hi r).unique_tags y.property ((tags_write _ _ hi).trans h.2)⟩
  · intro m
    exact tags_move m (x.property.flip_in y.property (Or.inl m))

theorem forget_flip (x y : Clean f D) :
    Flip (fixed G) i (forget f D x).val (forget f D y).val ↔ Flip f i x.val y.val :=
  or_congr (forget_move x y) (forget_move y x)

end Finite

end ClockNetwork
