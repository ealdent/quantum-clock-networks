import Formal.ClockOverlapInvariant

/-! Restrict the classification to what can be read from the pads,
flags, marks and a single pointer. No varying information in the
unseen field survives in such a contact-invariant reading. -/
noncomputable section
namespace ClockNetwork.Overlap.Wire
open Resident Resident.Ring
variable {n : ℕ} {X : Type}

theorem empty_record (b : Bool) (g r : Mask n) : (sample b g).record = (sample b r).record := by
  simp [sample,Word.record,Word.data,Word.input,Book.blank,world,see,ink]

theorem visible_class (h : 2 ≤ n) (f : Report (Fin n) × Bool → X) :
    Invariant One (fun x => f x.record) ↔ ∃ d : Bool → X, ∀ x : Word n, f x.record = d x.bit := by
  rw [single_class h]
  constructor
  · rintro ⟨d,t⟩
    refine ⟨fun b => f (sample b (Book.blank false)).record,fun x => ?_⟩
    exact (t x).trans ((t (sample x.bit x.field)).symm.trans
      (congrArg f (empty_record _ _ _)))
  · rintro ⟨d,t⟩
    exact ⟨fun b _ => d b,t⟩

theorem old_class (h : 2 ≤ n) (f : Report (Fin n) → X)
    (k : Invariant One (fun x => f x.record.1)) (x y : Word n) :
    f x.record.1 = f y.record.1 := by
  obtain ⟨d,t⟩ := (visible_class h (fun w => f w.1)).mp k
  let a := sample x.bit (Book.blank false : Mask n)
  let b := sample y.bit (Book.blank false : Mask n)
  have e : a.record.1 = b.record.1 := by
    simp [a,b,sample,Word.record,Word.data,Word.input,Book.blank,world,see,ink]
  exact (t x).trans <| (t a).symm.trans <| (congrArg f e).trans <| (t b).trans (t y).symm

/-- On the unmodified notebook even hidden labels invariant under
all its contacts are constant on the minimum words. -/
theorem old_device [NeZero n] (h : 2 ≤ n) (f : Point n → X)
    (k : ∀ p x, f (step p x) = f x) (s t : Point n)
    (hs : penalty s = 0) (ht : penalty t = 0) : f s = f t := by
  classical
  let m (x) : ℂ := if f x = f t then 1 else 0
  have e := all_minima h m (fun p x => by simp [m,k]) s t hs ht
  simpa [m] using e

/-- The visible class is nonconstant, even for the same original report. -/
theorem distinct (n : ℕ) :
    ∃ x y : Word n, x.record.1 = y.record.1 ∧ x.bit ≠ y.bit := by
  refine ⟨sample false (Book.blank false),sample true (Book.blank false),?_,Bool.false_ne_true⟩
  simp [sample,Word.record,Word.data,Word.input,Book.blank,world,see,ink]

end ClockNetwork.Overlap.Wire
