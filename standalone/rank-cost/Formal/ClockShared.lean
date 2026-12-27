import Formal.ClockReuseLaw
import Formal.ClockSignal

/-!
A common clock pattern supports joint controllers without a global
adjustment of probabilities. The implementation is one local table on
a product alphabet, with all symbols written in the same activation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reuse

variable {V T B : Type}

open Token Relation

variable {G : SimpleGraph V}

def arrows (x : Word G B) (i j : V) := sees x j i

def shared (x : Word G B) : Wires V T := fun _ => arrows x

theorem shared_order {x : Word G B} (a : Ranked x) :
    WellFounded (edge (shared x : Wires V T)) := by
  obtain ⟨r,p⟩ := a
  apply (measure r).wf.mono
  rintro i j ⟨_,h⟩; exact p j i h

def joint (G : SimpleGraph V) (F : Control V T B) : Policy G (T → B) :=
  fun i m => F i fun t j => (m.val j).map (· t)

def reply (F : Control V T B) (x : Word G (T → B)) (j : V) : T → B :=
  F j fun t i => (slot x j i).map (· t)

variable {F : Control V T B} {x : Word G (T → B)}

theorem recorded (h : Honest (joint G F) x) {j : V} (e : x j ≠ none) :
    sent x j = some (reply F x j) := by
  obtain ⟨⟨m,b⟩,a⟩ := Option.ne_none_iff_exists'.mp e
  simp [sent,a,h.output j m b a,reply,joint,slot]

theorem obey (h : Honest (joint G F) x) :
    obeys (shared x) F (reply F x) := by
  intro j; unfold reply
  congr 1
  funext t i
  by_cases e : sees x j i
  · rw [h.contents j i e,recorded h (h.cites e)]
    rw [input,if_pos (show shared x t i j from e)]
    rfl
  rw [input,if_neg (show ¬shared x t i j from e),not_not.mp e]; rfl

theorem implementation {C : Type} {z : Word G C} (shape : Same x z)
    (r : Ranked x) (h : Honest (joint G F) x) :
    obeys (shared z) F (reply F x) ∧
    ∀ y, obeys (shared z) F y → y = reply F x := by
  have e : (shared z : Wires V T) = shared x :=
    funext fun _ => funext fun i => funext fun j => propext (shape.2 j i).symm
  rw [e]
  exact ⟨obey h,fun _ u => (unique (shared_order r) F).unique u (obey h)⟩

variable [DecidableEq V] [Fintype V] (q : Track G)
include q

theorem on_ring (F : Control V T B) (z : Pattern G) :
    let a := (answer q (joint G F) z).val.2
    (∀ j, a j ≠ none → sent a j = some (reply F a j)) ∧
    obeys (shared z.val.2) F (reply F a) ∧
    ∀ y, obeys (shared z.val.2) F y → y = reply F a := by
  have v := (answer q (joint G F) z).property
  exact ⟨fun _ t => recorded v.honest t,implementation (decode_shape _ (diagram q z))
    (v.built q).ranked v.honest⟩

theorem no_adjustment [Fintype T] [DecidableEq T] [Fintype B]
    (μ : Pattern G → ℝ) (n : ∀ z, 0 ≤ μ z) (p : ∑ z, μ z = 1) (F : Control V T B) :
    score μ (fun z => shared z.val.2) F = 1 :=
  exact_score _ _ p (fun z _ => shared_order (z.property.built q).ranked) n F

omit q [Fintype V] in
theorem reaches {i j t : V} {a : Word G Bool} (v : Valid (Circle.relay G i true) t a)
    (r : Ranked a) (e : i ≠ j) :
    sent a j = some true ↔ TransGen (arrows a) i j := by
  constructor
  · obtain ⟨k,p⟩ := r
    intro s
    induction j using (measure k).wf.induction with
    | h j ih =>
      have on : a j ≠ none := fun h => by rw [(sent_none ..).mpr h] at s; contradiction
      obtain ⟨_,l,h,u⟩ := ((Circle.relay_value v on).mp s).resolve_left (fun c => e c.1.symm)
      by_cases b : i = l
      · subst l; exact .single h
      exact (ih l (p _ _ h) b u).tail h
  intro d
  induction d with
  | @single w h =>
    have a := (Circle.relay_value v (v.honest.cites h)).mpr (Or.inl ⟨rfl,rfl⟩)
    exact (Circle.relay_value v (sees_active h)).mpr (Or.inr ⟨e.symm,i,h,a⟩)
  | @tail l j _ h ih =>
    apply (Circle.relay_value v (sees_active h)).mpr
    by_cases c : i = l
    · subst l
      exact Or.inr ⟨e.symm,i,h,(Circle.relay_value v (v.honest.cites h)).mpr (Or.inl ⟨rfl,rfl⟩)⟩
    exact Or.inr ⟨e.symm,l,h,ih c⟩

theorem sampled_route (z : Pattern G) {i j : V} (e : i ≠ j) :
    sent (answer q (Circle.relay G i true) z).val.2 j = some true ↔
    TransGen (arrows z.val.2) i j := by
  have v := (answer q (Circle.relay G i true) z).property
  have s := decode_shape (Circle.relay G i true) (diagram q z)
  rw [reaches v (v.built q).ranked e]
  exact ⟨TransGen.mono (fun i j => (s.2 j i).mp), TransGen.mono (fun i j => (s.2 j i).mpr)⟩

end ClockNetwork.Reuse
