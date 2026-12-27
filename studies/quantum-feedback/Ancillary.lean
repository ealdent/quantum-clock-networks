import Std

/-!
A table entry maps each possible local memory to a symbol. The first
section checks the precise cylinder event and its invariance to unused
entries, given a correct unique solver. The next section checks a
three-point coefficient extraction over ordered fields. The last section
verifies the cyclic example on all tables, including failure on two copies
and the obstruction to local table moves. No Hilbert-space result is
assumed or formalized.
-/
namespace Ancillary
variable {V W : Type} {M X : V → Type}

abbrev Tables (V : Type) (M X : V → Type) := (i : V) → M i → X i

structure System (V W : Type) (M X : V → Type) where
  memory : (i : V) → W → M i
  symbol : (i : V) → W → X i
  solve : Tables V M X → W
  correct : ∀ t i, t i (memory i (solve t)) = symbol i (solve t)
  unique : ∀ t w, (∀ i, t i (memory i w) = symbol i w) → solve t = w

variable (S : System V W M X)

theorem cylinder (w : W) : (fun t => S.solve t = w) =
    (fun t : Tables V M X => ∀ i, t i (S.memory i w) = S.symbol i w) := by
  funext t
  apply propext
  constructor
  · rintro rfl
    exact S.correct t
  · exact S.unique t w

theorem unqueried (u t : Tables V M X)
    (same : ∀ i, t i (S.memory i (S.solve u)) = u i (S.memory i (S.solve u))) :
    S.solve t = S.solve u :=
  S.unique t _ (fun i => (same i).trans (S.correct u i))

theorem no_self (i : V) (t u : Tables V M X) (only : ∀ j, j ≠ i → t j = u j) :
    S.memory i (S.solve t) = S.memory i (S.solve u) := by
  classical
  by_cases same : S.memory i (S.solve t) = S.memory i (S.solve u)
  · exact same
  let z : Tables V M X := fun j m => if m = S.memory j (S.solve t) then t j m else u j m
  have a : S.solve z = S.solve t := unqueried S t z (fun j => by simp [z])
  have b : S.solve z = S.solve u := by
    apply unqueried S
    intro j
    by_cases e : j = i
    · subst j; simp [z,Ne.symm same]
    · simp [z,only j e]
  exact congrArg (S.memory i) (a.symm.trans b)

theorem distinguish (i : V) (m : M i)
    (u t : Tables V M X) (hit : S.memory i (S.solve u) = m)
    (only : ∀ j, j ≠ i → u j = t j) (diff : u i m ≠ t i m) :
    S.symbol i (S.solve u) ≠ S.symbol i (S.solve t) := by
  have hit' := (no_self S i u t only).symm.trans hit
  rw [← S.correct u i, ← S.correct t i, hit, hit']
  exact diff

/-- Substituting the tested local row into any context reaching that
memory forces its entry to appear, regardless of the unqueried values. -/
theorem query (i : V) (m : M i) (u : Tables V M X) (hit : S.memory i (S.solve u) = m)
    (row : M i → X i) :
    ∃ t : Tables V M X, t i = row ∧ (∀ j, j ≠ i → t j = u j) ∧
      S.memory i (S.solve t) = m ∧ S.symbol i (S.solve t) = row m := by
  classical
  let t : Tables V M X := fun j => if e : i = j then e ▸ row else u j
  have localRow : t i = row := by simp [t]
  have elsewhere : ∀ j, j ≠ i → t j = u j := fun j h => by simp [t,Ne.symm h]
  have whereRead := (no_self S i t u elsewhere).trans hit
  refine ⟨t,localRow,elsewhere,whereRead,?_⟩
  rw [← S.correct t i,whereRead,localRow]

#print axioms cylinder
#print axioms unqueried
#print axioms no_self
#print axioms distinguish
#print axioms query

section Ratios
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
   [IsLinearOrder R] [OrderedRing R]

/-- A coefficient of z cannot survive a constant
A + B z + C/z sampled at 1, 2 and 3. -/
theorem three_samples (a b c d : R)
    (e : a+b+c=d) (f : 2*a+4*b+c=2*d) (g : 3*a+9*b+c=3*d) :
    b = 0 ∧ c = 0 ∧ a = d := by grind

theorem two_contexts (a b c x y z d : R)
    (e : a+b+c-(x+y+z)=d)
    (f : 2*a+4*b+c-(2*x+4*y+z)=2*d)
    (g : 3*a+9*b+c-(3*x+9*y+z)=3*d) : b=y ∧ c=z := by
  have h := three_samples (a-x) (b-y) (c-z) d (by grind) (by grind) (by grind)
  grind

#print axioms three_samples
#print axioms two_contexts
end Ratios

namespace Loop
abbrev Word := Bool × Bool × Bool
abbrev Row := Bool × Bool
def mem : Word → Word
  | (a,b,c) => (!b && c, !c && a, !a && b)
def pick (t : Row) (x : Bool) := if x then t.2 else t.1
def read (a b c : Row) (m : Word) : Word :=
  (pick a m.1, pick b m.2.1, pick c m.2.2)
def solve (a b c : Row) := read a b c (mem (a.1,b.1,c.1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem loop_iff : ∀ a b c : Row, ∀ x : Word,
    (read a b c (mem x) = x) ↔ (solve a b c = x) := by
  simp only [Prod.forall]
  decide +kernel

theorem solved (a b c : Row) :
    read a b c (mem (solve a b c)) = solve a b c :=
  (loop_iff _ _ _ _).mpr rfl

theorem cyclic_witness (a : Row) :
    solve a (true,false) (false,false) = (a.1,!a.1,false) ∧
    mem (solve a (true,false) (false,false)) = (false,a.1,!a.1) := by
  rcases a with ⟨_|_,_|_⟩ <;> decide

/-- At all three sites, doing nothing at input zero causes the answer
000 if all are held together. A one-table change that leaves this
world must change its zero entry. -/
theorem fixed_zeros : ∀ a b c : Row,
    solve a b c = (false,false,false) ↔
      a.1=false ∧ b.1=false ∧ c.1=false := by
  simp only [Prod.forall]
  decide +kernel

theorem rotate : ∀ a b c : Row,
    solve b c a = ((solve a b c).2.1,(solve a b c).2.2,(solve a b c).1) := by
  simp only [Prod.forall]
  decide +kernel

/-- A simultaneous policy on two instances. Each laboratory sees just
its two local memories. -/
def joint (m n : Word) : Word × Word :=
  ((false,false,!n.2.2),(m.1,!n.2.1,false))

theorem two_copies : ∃ p q : Word × Word, p ≠ q ∧
    joint (mem p.1) (mem p.2) = p ∧ joint (mem q.1) (mem q.2) = q := by
  exact ⟨((false,false,false),(false,true,false)),
    ((false,false,true),(true,false,false)), by decide⟩

#print axioms loop_iff
#print axioms solved
#print axioms cyclic_witness
#print axioms fixed_zeros
#print axioms rotate
#print axioms two_copies
end Loop
end Ancillary
