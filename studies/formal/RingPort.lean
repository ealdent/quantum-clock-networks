import Formal.RingStation

/-!
A small space of selected local coordinates. A label and a private
assignment determine a physical column precisely when equality of labels
is equivalent to equality of all bits incident at the group.
-/
noncomputable section
namespace RingPort
open RingStation RingGraph RingWiring RingLocal RingObservation RingTensor RingGrid
open RingBundle RingRows RingSignal RingCode

def small : RingLabs.Layout where
  dim p := match p with
    | .endA | .endC => Fintype.card (Four × Bit)
    | .hubB => Fintype.card (Bit × Legs)
    | .satP | .satQ => Fintype.card Legs
  pos p := by cases p <;> exact Fintype.card_pos
  a := pack
  c := pack
  b := pack
  p := pack
  q := pack

theorem ports (m : Mode) (p : Site) (hp : p ∈ used m) (u : RingLabs.Input small p) :
    ∃ x y, ∃ i : Index m, chosen m small x y i p = u := by
  cases m <;> cases p
  · obtain ⟨⟨x,k⟩,hk⟩ := (Fintype.equivFin (Four × Bit)).surjective u
    exact ⟨x,0,k,hk⟩
  · obtain ⟨⟨y,k⟩,hk⟩ := (Fintype.equivFin (Four × Bit)).surjective u
    exact ⟨0,y,k,hk⟩
  · exact False.elim (by revert hp; decide)
  · obtain ⟨⟨a,c⟩,hk⟩ := (Fintype.equivFin Legs).surjective u
    exact ⟨pair a 0,pair c 0,(0:Bit),by simpa [chosen,single,small,pack] using hk⟩
  · obtain ⟨⟨b,d⟩,hk⟩ := (Fintype.equivFin Legs).surjective u
    exact ⟨pair 0 b,pair 0 d,(0:Bit),by simpa [chosen,single,small,pack] using hk⟩
  · obtain ⟨⟨z,i⟩,hk⟩ := (Fintype.equivFin (Four × Bit)).surjective u
    exact ⟨pair (lo z) 0,pair (hi z) 0,((i,0):Legs),
      by simpa [chosen,double,small,pack] using hk⟩
  · obtain ⟨⟨z,i⟩,hk⟩ := (Fintype.equivFin (Four × Bit)).surjective u
    exact ⟨pair 0 (lo z),pair (hi z) 0,((0,i):Legs),
      by simpa [chosen,double,small,pack] using hk⟩
  · obtain ⟨⟨d,i⟩,hk⟩ := (Fintype.equivFin (Bit × Legs)).surjective u
    exact ⟨0,pair 0 d,i,by simpa [chosen,double,small,pack] using hk⟩
  · obtain ⟨⟨a,d⟩,hk⟩ := (Fintype.equivFin Legs).surjective u
    exact ⟨pair a 0,pair 0 d,((0,0):Legs),by simpa [chosen,double,small,pack] using hk⟩
  · obtain ⟨⟨b,d⟩,hk⟩ := (Fintype.equivFin Legs).surjective u
    exact ⟨pair 0 b,pair 0 d,((0,0):Legs),by simpa [chosen,double,small,pack] using hk⟩

theorem descend {A B C : Type} (f : A → B) (h : A → C) (onto : Function.Surjective f)
    (same : ∀ a b, h a = h b ↔ f a = f b) : ∃ e : B ↪ C, ∀ a, e (f a) = h a := by
  choose g hg using onto
  refine ⟨⟨h ∘ g,?_⟩,?_⟩
  · intro x y eq
    simpa only [hg] using (same (g x) (g y)).mp eq
  · intro a
    exact (same _ _).mpr (hg (f a))

variable {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {R : RingHaar.Ring E} {X : Links E L}
    {m : Mode} {B : Active m → Type} [∀ p, Nonempty (B p)]

def sigAt (φ : Aux L ≃ Index m × (∀ p, B p)) (p : Active m) (z : Four × Four × Aux L) :=
  (chosen m small z.1 z.2.1 (φ z.2.2).1 p.val,(φ z.2.2).2 p)

omit [Fintype L] [DecidableEq L] in
theorem sig_onto (φ : Aux L ≃ Index m × (∀ p, B p)) (p : Active m) :
    Function.Surjective (sigAt φ p) := by
  rintro ⟨u,b⟩
  obtain ⟨x,y,i,hi⟩ := ports m p.val p.property u
  let w : ∀ p, B p := Function.update (fun j => Classical.arbitrary (B j)) p b
  refine ⟨(x,y,φ.symm (i,w)),?_⟩
  simp [sigAt,w,hi]

omit [Fintype L] [DecidableEq L] in
theorem columns (g : E → Active m) (bits : E → Four) (φ : Aux L ≃ Index m × (∀ p, B p))
    (p : Active m)
    (ok : ∀ x y f x' y' f',
      (See p.val (route R (fun i => (g i).val)) (fun i => digit x y (bits i))
        (fun i => digit x' y' (bits i)) ∧
       See p.val (assist X (fun i => (g i).val)) f f') ↔
      (chosen m small x y (φ f).1 p.val = chosen m small x' y' (φ f').1 p.val ∧
        (φ f).2 p = (φ f').2 p)) :
    ∃ c : RingLabs.Input small p.val × B p ↪ (Team g p → Input L),
      ∀ x y f (i : Team g p),
      c (chosen m small x y (φ f).1 p.val,(φ f).2 p) i =
        basis R X (word bits x y,f) i.val := by
  let h (a : Four × Four × Aux L) (i : Team g p) :=
    basis R X (word bits a.1 a.2.1,a.2.2) i.val
  have same : ∀ a b, h a = h b ↔ sigAt φ p a = sigAt φ p b := by
    rintro ⟨x,y,f⟩ ⟨x',y',f'⟩
    have d := access R X (fun i => (g i).val) p.val (word bits x y) (word bits x' y') f f'
    simp only [show value (word bits x y) = fun i => digit x y (bits i) from
      funext (value_word _ _ _), show value (word bits x' y') = fun i => digit x' y' (bits i)
      from funext (value_word _ _ _),ok] at d
    simp only [sigAt,Prod.mk.injEq,← d]
    constructor
    · intro e i hi
      exact congrFun e ⟨i,Subtype.ext hi⟩
    · intro e
      exact funext fun i => e i.val (congrArg Subtype.val i.property)
  obtain ⟨c,hc⟩ := descend (sigAt φ p) h (sig_onto φ p) same
  exact ⟨c,fun x y f i => congrFun (hc (x,y,f)) i⟩

omit [Fintype L] [DecidableEq L] in
theorem assemble [∀ p, Fintype (B p)] [∀ p, DecidableEq (B p)]
    (g : E → Active m) (bits : E → Four) (onto : Function.Surjective bits)
    (φ : Aux L ≃ Index m × (∀ p, B p))
    (ok : ∀ (p : Active m) x y f x' y' f',
      (See p.val (route R (fun i => (g i).val)) (fun i => digit x y (bits i))
        (fun i => digit x' y' (bits i)) ∧
       See p.val (assist X (fun i => (g i).val)) f f') ↔
      (chosen m small x y (φ f).1 p.val = chosen m small x' y' (φ f').1 p.val ∧
        (φ f).2 p = (φ f').2 p)) :
    Nonempty (Grouping (basis R X) m small) := by
  choose c hc using fun p => columns (R := R) (X := X) g bits φ p (ok p)
  exact ⟨{
    group := g
    bits := bits
    onto := onto
    privateBits := B
    divide := φ
    column := c
    correct := fun x y f p => hc p x y f }⟩

end RingPort
