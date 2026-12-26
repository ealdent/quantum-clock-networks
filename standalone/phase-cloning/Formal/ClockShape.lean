import Formal.ClockTranslation

/-!
Every legal clock word is one origin and one shape. Moving into the
co-moving frame preserves the entire graph of writes and erasures.
Within a shape graph every state has a path to the blank vertex.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

abbrev Shape (n : ℕ) [NeZero n] [Fact (2 < n)] := {x : Row n // Valid (rule n) 0 x}
def start (n : ℕ) [NeZero n] [Fact (2 < n)] : Shape n := ⟨_,valid_blank ..⟩
instance inhabitedShape : Nonempty (Shape n) := ⟨start n⟩

def move (a b : Shape n) := arm (rule n) 0 a.val b.val
def rank (a : Shape n) := (ClockNetwork.active a.val).card
theorem reverse {a b : Shape n} (k : move a b) : move b a := Link.symm k

theorem path (a : Shape n) : Laplacian.Path move rank (start n) a := by
  rcases a with ⟨x,h⟩
  have p := activation_path (rule n) (track n) h
  induction p with
  | start => exact .start
  | @step x y _ e s ih =>
    have k : Valid (rule n) 0 x := Link.preserves e h
    exact .step (ih k) e s

theorem propagate (P : Shape n → Prop) (p : P (start n))
    (k : ∀ i j, P i → move i j → P j) (a : Shape n) : P a := by
  have h := path a
  induction h with
  | start => exact p
  | step _ e _ ih => exact k _ _ ih (reverse e)

theorem reaches (P : Shape n → Prop) (z : ∃ a, P a)
    (k : ∀ i j, P i → move i j → P j) : ∀ a, P a := by
  apply propagate P _ k
  by_contra h
  obtain ⟨a,u⟩ := z
  exact propagate (fun i => ¬ P i) h (fun i j g e s => g (k j i s (reverse e))) a u

def seated (t : ZMod n) (a : Shape n) : Row n := shift (-t) a.val

theorem vacant (t : ZMod n) (a : Shape n) :
    seated t a = blank (graph n) Unit ↔ a = start n := by
  constructor
  · intro e
    have k := congrArg (shift t) e
    have d := shift_twice (-t) a.val
    rw [neg_neg] at d
    rw [seated,starts,d] at k
    exact Subtype.ext k
  rintro rfl; rfl

theorem fits (t : ZMod n) (a : Shape n) : Valid (rule n) t (seated t a) :=
  (translated _ _ _).mpr (by simpa using a.property)

theorem fixed_graph (t : ZMod n) (a b : Shape n) :
    arm (rule n) t (seated t a) (seated t b) ↔ move a b := by
  rw [seated,seated,edges,add_neg_cancel]; rfl

def describe (n : ℕ) [NeZero n] [Fact (2 < n)] :
    ZMod n × Shape n ≃ Good (rule n) where
  toFun z := ⟨(z.1,seated z.1 z.2),fits _ _⟩
  invFun z := (z.val.1,⟨shift z.val.1 z.val.2,(translated ..).mpr (by simpa using z.property)⟩)
  left_inv := by
    rintro ⟨t,x⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    simpa only [neg_neg] using shift_twice (-t) x.val
  right_inv := by
    rintro ⟨⟨t,x⟩,h⟩
    exact Subtype.ext (Prod.ext rfl (shift_twice t x))

theorem size (n : ℕ) [NeZero n] [Fact (2 < n)] :
    (Fintype.card (Shape n):ℝ) = Circle.multiplicity n := by
  have h := (count_via (rule n) (describe n)).symm
  rw [state_count,casesCount,Fintype.card_prod,ZMod.card] at h
  have s := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne n)) h
  rw [s,Circle.multiplicity,Nat.cast_add,Nat.cast_one]

end ClockNetwork.Resonance
