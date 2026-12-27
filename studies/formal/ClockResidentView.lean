import Formal.ClockStillGround

/-!
Reports at different undated configurations of the same register bank.
The observer sees the flag, two persistent data bits and a parity bit at
each cell. It has no direct readout of the source. The proofs below need
no choice of a chain, no probabilities on clock values and no dynamics.
-/
noncomputable section
namespace ClockNetwork.Resident
open StillGround

variable {I : Type}

@[ext] structure World (I : Type) where
  source : Cube I
  left : Cube I
  right : Cube I

@[ext] structure Report (I : Type) where
  flag : Cube I
  left : Cube I
  right : Cube I
  mark : Cube I

def worldEquiv : World I ≃ Cube I × Cube I × Cube I :=
  ⟨fun w => (w.source,w.left,w.right), fun t => ⟨t.1,t.2.1,t.2.2⟩,
   fun _ => rfl, fun _ => rfl⟩

instance [Fintype I] [DecidableEq I] : Fintype (World I) :=
  Fintype.ofEquiv _ worldEquiv.symm

def ink (a x l r : Bool) : Bool := (l ^^ r) ^^ (a && x)

def see (a : Cube I) (w : World I) : Report I :=
  ⟨a, w.left, w.right, fun i => ink (a i) (w.source i) (w.left i) (w.right i)⟩

def read (r : Report I) (i : I) : Bool := (r.left i ^^ r.right i) ^^ r.mark i

@[simp] theorem decoded (a : Cube I) (w : World I) (i : I) :
    read (see a w) i = (a i && w.source i) := by
  simp only [read, see, ink]
  cases w.left i <;> cases w.right i <;> cases a i <;> cases w.source i <;> rfl

def sub (a b : Cube I) : Prop := ∀ i, a i = true → b i = true

/-- An operational comparison. One decoder must work for *all* data,
including both values of any as yet unread bit. -/
def Recover (a b : Cube I) : Prop :=
  ∃ f : Report I → Report I, ∀ w : World I, f (see b w) = see a w

def restrictTo (a : Cube I) (r : Report I) : Report I :=
  ⟨a, r.left, r.right, fun i => if a i then r.mark i else r.left i ^^ r.right i⟩

theorem restore {a b : Cube I} (h : sub a b) (w : World I) :
    restrictTo a (see b w) = see a w := by
  refine Report.ext rfl rfl rfl ?_
  funext i
  cases e : a i with
  | false => simp [restrictTo, see, e, ink]
  | true => simp [restrictTo, see, e, h i e, ink]

variable [DecidableEq I]

def twin (i : I) (w : World I) : World I :=
  { w with source := StillGround.flip i w.source }

@[simp] theorem twins (i : I) (w : World I) : twin i (twin i w) = w := by
  simp [twin]

theorem unseen {a : Cube I} {i : I} (h : a i = false) (w : World I) :
    see a (twin i w) = see a w := by
  refine Report.ext rfl rfl rfl ?_
  funext j
  by_cases e : j = i
  · subst j
    simp [see, ink, twin, h]
  · simp [see, ink, twin, StillGround.flip, e]

theorem recover_iff (a b : Cube I) : Recover a b ↔ sub a b := by
  constructor
  · rintro ⟨f,hf⟩ i hi
    by_contra! he
    have e : b i = false := by simpa using he
    let w : World I := ⟨fun _ => false, fun _ => false, fun _ => false⟩
    have eq := (hf (twin i w)).symm.trans ((congrArg f (unseen e w)).trans (hf w))
    have := congrArg (fun r => read r i) eq
    simp [hi, twin, StillGround.flip, w] at this
  · exact fun h => ⟨restrictTo a, restore h⟩

/-- A one-cell comparison on the raw report. The map works in either
direction, including on words not satisfying the record rule. -/
def toggle (i : I) (x : Bool) (r : Report I) : Report I :=
  { r with flag := StillGround.flip i r.flag,
           mark := fun j => r.mark j ^^ (decide (j = i) && x) }

@[simp] theorem toggle_twice (i : I) (x : Bool) (r : Report I) :
    toggle i x (toggle i x r) = r := by
  refine Report.ext (flip_flip i _) rfl rfl ?_
  funext j
  simp [toggle]

theorem toggle_ink (a x l r : Bool) : (ink a x l r ^^ x) = ink (!a) x l r := by
  cases a <;> cases x <;> simp [ink]

theorem contact (i : I) (a : Cube I) (w : World I) :
    toggle i (w.source i) (see a w) = see (StillGround.flip i a) w := by
  refine Report.ext rfl rfl rfl ?_
  funext j
  by_cases e : j = i
  · subst j
    simp [toggle, see, StillGround.flip, toggle_ink]
  · simp [toggle, see, StillGround.flip, e]

theorem one_more {a : Cube I} {i : I} (h : a i = false) :
    Recover a (StillGround.flip i a) ∧ ¬ Recover (StillGround.flip i a) a ∧
    ∀ w : World I, read (see (StillGround.flip i a) w) i = w.source i := by
  rw [recover_iff, recover_iff]
  refine ⟨fun j hj => ?_, fun g => ?_, fun w => ?_⟩
  · have e : j ≠ i := fun H => by subst j; simp [h] at hj
    simp [StillGround.flip, e, hj]
  · have t := g i (by simp [StillGround.flip, h])
    simp [h] at t
  · simp [StillGround.flip, h]

/-- Every selected class of old reports splits exactly in half, for
every predictor. Counts, not a particular estimator, prove freshness. -/
theorem fair [Fintype I] {a : Cube I} {i : I} (h : a i = false)
    (keep guess : Report I → Bool) :
    (∑ w : World I, if keep (see a w) && (guess (see a w) == w.source i) then 1 else 0 : ℕ) =
    ∑ w : World I, if keep (see a w) && (guess (see a w) != w.source i) then 1 else 0 := by
  let e : World I ≃ World I := ⟨twin i, twin i, twins i, twins i⟩
  rw [← Equiv.sum_comp e (fun w => if keep (see a w) && (guess (see a w) == w.source i)
    then (1:ℕ) else 0)]
  apply Finset.sum_congr rfl
  intro w _
  have v : see a (e w) = see a w := unseen h w
  have t : (e w).source i = !w.source i := by simp [e, twin, StillGround.flip]
  rw [v, t]
  cases guess (see a w) <;> cases w.source i <;> rfl

end ClockNetwork.Resident
