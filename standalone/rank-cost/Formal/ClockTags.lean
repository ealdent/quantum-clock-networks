import Formal.ClockRoots

/-!
Forget the values and keep only the presence of a receipt at each end
of an edge. This projection is used on components with arbitrary bad
records as well as on the component containing the blank state.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

abbrev Tags (G : SimpleGraph V) := Word G Unit

def fixed (G : SimpleGraph V) : Policy G Unit := fun _ _ => ()

def maskView (D : Finset V) {i : V} (m : View G B i) : View G Unit i :=
  ⟨fun j => if j ∈ D then (m.val j).map (fun _ => ()) else none, by
    intro j n; simp [m.property j n]⟩

def tags (D : Finset V) (x : Word G B) : Tags G :=
  fun i => if i ∈ D then (x i).map (fun r => (maskView D r.1,())) else none

variable {f : Policy G B} {D S : Finset V} {q x y : Word G B} {i j : V}

theorem tags_in (hi : i ∈ D) (x : Word G B) :
    tags D x i = (x i).map (fun r => (maskView D r.1,())) := if_pos hi

theorem tags_out (hi : i ∉ D) (x : Word G B) : tags D x i = none := if_neg hi

theorem tags_on (x : Word G B) (D : Finset V) (i : V) :
    tags D x i ≠ none ↔ i ∈ D ∧ x i ≠ none := by
  by_cases h : i ∈ D <;> simp [tags,h]

theorem tags_signal (x : Word G B) (D : Finset V) (i : V) :
    sent (tags D x) i = if i ∈ D then (sent x i).map (fun _ => ()) else none := by
  by_cases h : i ∈ D <;> simp [sent,tags,h,Function.comp_def]

theorem tags_slot (h : i ∈ D) (x : Word G B) (j : V) :
    slot (tags D x) i j =
      if j ∈ D then (slot x i j).map (fun _ => ()) else none := by
  unfold slot
  rw [tags_in h]
  cases x i <;> simp [maskView]

theorem tags_sees (x : Word G B) (D : Finset V) (i j : V) :
    sees (tags D x) i j ↔ i ∈ D ∧ j ∈ D ∧ sees x i j := by
  by_cases h : i ∈ D
  · by_cases e : j ∈ D <;> simp [sees,tags_slot h,h,e]
  · simp [sees,slot_none (tags_out h x),h]

theorem tags_ready (h : ready x i) (D : Finset V) : ready (tags D x) i := by
  refine ⟨by simp [tags,h.1], fun j => ?_⟩
  by_contra n
  exact ((tags_sees _ _ _ _).mp n).2.2 (h.2 j)

theorem mask_listen (x : Word G B) (D : Finset V) (i : V) :
    maskView D (listen x i) = listen (tags D x) i := by
  apply Subtype.ext
  funext j
  by_cases a : G.Adj i j <;> by_cases b : j ∈ D <;> simp [listen,maskView,tags_signal,a,b]

theorem tags_write (f : Policy G B) (x : Word G B) (hi : i ∈ D) :
    tags D (write f x i) = write (fixed G) (tags D x) i := by
  funext j
  by_cases n : j = i
  · subst j; simp [tags_in hi,write_self,mask_listen,fixed]
  rw [write_ne _ _ n]; simp [tags,write_ne _ _ n]

theorem tags_move (m : Move f i x y) (hi : i ∈ D) :
    Move (fixed G) i (tags D x) (tags D y) :=
  ⟨tags_ready m.1 D,by rw [← m.2,tags_write _ _ hi]⟩

theorem tags_blank (G : SimpleGraph V) (B : Type) (D : Finset V) :
    tags D (blank G B) = blank G Unit := by funext; simp [blank,tags]

section Finite
variable [Fintype V]

theorem tags_base (q : Word G B) (D : Finset V) :
    tags (D \ active q) q = blank G Unit := by
  funext i
  by_cases e : i ∈ D \ active q
  · simp [tags_in e,inactive.mp (mem_sdiff.mp e).2,blank]
  exact tags_out e _

theorem Grow.projects (p : Grow f D q x) :
    Grow (fixed G) (D \ active q) (blank G Unit) (tags (D \ active q) x) := by
  induction p with
  | start => rw [tags_base]; exact .start
  | @add y i r hi a ih =>
    have ai := mem_sdiff.mpr ⟨hi,inactive.mpr (r.ready_base a).1⟩
    rw [tags_write _ _ ai]
    exact ih.add ai (tags_ready a _)

theorem Grow.no_old_reader (p : Grow f D q x) (free : q i = none) (on : x i ≠ none)
    (outside : j ∉ D \ active q) : slot x j i = none := by
  have e : x j = q j := by
    by_cases k : j ∈ D
    · exact p.fixes (mem_active.mp (by by_contra a; exact outside (mem_sdiff.mpr ⟨k,a⟩)))
    exact p.outside k
  rw [slot_congr e,(p.not_cited free on).2]

theorem Grow.tags_injective (p : Grow f D q x) (r : Grow f D q y)
    (h : tags (D \ active q) x = tags (D \ active q) y) : x = y := by
  induction p generalizing y with
  | start =>
    rw [tags_base] at h
    funext i
    by_cases on : q i ≠ none
    · exact (r.fixes on).symm
    by_cases hi : i ∈ D
    · have free := not_not.mp on
      symm
      rw [free]
      by_contra n
      have t := (tags_on _ (D \ active q) i).mpr ⟨mem_sdiff.mpr ⟨hi,inactive.mpr free⟩,n⟩
      rw [← h] at t; exact t rfl
    exact (r.outside hi).symm
  | @add z i b hi a ih =>
    have free := (b.ready_base a).1
    have ai := mem_sdiff.mpr ⟨hi,inactive.mpr free⟩
    rw [tags_write _ _ ai] at h
    have step : Move (fixed G) i (tags (D \ active q) z) (tags (D \ active q) y) :=
      ⟨tags_ready a _,h⟩
    have on := ((tags_on _ _ _).mp step.on).2
    have last : ∀ j, slot y j i = none := by
      intro j
      by_cases hj : j ∈ D \ active q
      · by_contra n
        exact (tags_sees _ _ _ _).mpr ⟨hj,ai,n⟩ (step.unseen j)
      exact r.no_old_reader free on hj
    obtain ⟨w,pw,_,m⟩ := r.peel free on last
    have hzw := ih pw (step.restore.symm.trans (tags_move m ai).restore)
    rw [hzw,m.2]

end Finite

end ClockNetwork
