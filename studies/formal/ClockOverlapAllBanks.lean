import Formal.ClockOverlapThreshold

/-! Exactly the information in a simultaneous reading of the stack.
A visible report fixes its own flag pattern. The comparison of possible
lamp assignments is over genuine realizations of that pattern. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

open Classical
variable [NeZero m] {s : Line n m}

def allFlags (s : Line n m) : Mask n := fun i => decide (exposed s i)
def contents (s : Line n m) (w : World (Fin n)) := fun k => view (s k).flags w

theorem real_reading [NeZero n] (h : 2 ≤ n) (a : Valid s) :
    visible s = contents s (s 0).data := funext (report h a)

theorem equivalent (s : Line n m) (v w : World (Fin n)) :
    contents s v = contents s w ↔ view (allFlags s) v = view (allFlags s) w := by
  rw [Pair.equal]
  constructor
  · intro k
    obtain ⟨p,q,r,_⟩ := Pair.equal.mp (congrFun k 0)
    refine ⟨p,q,r,fun i t => ?_⟩
    obtain ⟨u,f⟩ := of_decide_eq_true t
    exact lit (congrFun k u) f
  · rintro ⟨p,q,r,f⟩
    exact funext fun k => Pair.equal.mpr ⟨p,q,r,fun i a =>
      f i (decide_eq_true (show exposed s i from ⟨k,a⟩))⟩

theorem varies [NeZero n] (h : 2 ≤ n) (a : Valid s) (w : World (Fin n)) :
    ∃ t : Line n m, Valid t ∧ (∀ k, (t k).flags = (s k).flags) ∧ visible t = contents s w := by
  obtain ⟨x,v⟩ := realizes w
  let replace := fun y : Word n => ({x with flags := y.flags} : Word n)
  have k (b : Bool) (y : Word n) : replace (face b y) = face b (replace y) := by
    cases b <;> rfl
  let t := fun j => replace (s j)
  have d (i : ℕ) : bank t i = replace (bank s i) := by
    unfold bank
    split <;> rfl
  have u : Valid t := by
    refine ⟨fun i e => ?_,fun i e => ?_⟩
    · rw [window,d,d,adjacent h a e,k]
      exact (facing h (x := replace (bank s i)) (a.pairs i e).1 _).1
    · rw [d,d,d]
      exact a.triples i e
  refine ⟨t,u,fun _ => rfl,?_⟩
  rw [real_reading h u,← v]
  rfl

def Acquired (s t : Line n m) (w : World (Fin n)) (i : Fin n) :=
  (∀ v, contents t v = contents t w → contents s v = contents s w) ∧
  (∃ v, contents s v = contents s w ∧ v.source i ≠ w.source i) ∧
  (∀ v, contents t v = contents t w → v.source i = w.source i)

theorem acquisition (s t : Line n m) (w : World (Fin n)) (i : Fin n) :
    Acquired s t w i ↔ Gain (allFlags s) (allFlags t) w i := by
  simp only [Acquired,equivalent,Gain,Knows]
  push_neg
  rfl

theorem saturated (h : 2 ≤ n) (l : n ≤ m) (a : Valid s) (t : Line n m)
    (w : World (Fin n)) (i : Fin n) : ¬ Acquired s t w i := by
  rw [acquisition]
  obtain ⟨j,d⟩ := covers h a l
  intro k
  apply k.2.1
  rw [knows_iff]
  by_cases v : i = j
  · subst j
    exact Or.inr fun u ne => decide_eq_true (d u ne)
  · exact Or.inl (decide_eq_true (d i v))

end ClockNetwork.Overlap.Stack
