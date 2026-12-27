import Init

/-!
The local physical calculation is a hypothesis of the model, proved on paper:
an incorrect incoming parity leaves a traceless private factor and contributes
zero. This file proves the resulting finite automaton exactly recognizes its
chosen permutation in an arbitrary ensemble of full routes.
-/
namespace ParityDecoder

universe u
variable {E : Type u} [DecidableEq E]

/-- The next requested name after a in the query list. -/
def nextIn (a : E) : List E → Option E
  | [] => none
  | x :: xs => if x = a then xs.head? else nextIn a xs

/-- data = label of the incoming parity. none is the accepting end marker. -/
def check (table : E → Option E) : Option E → List E → Bool
  | code, [] => code.isNone
  | code, a :: p =>
    if code = some a then check table (table a) p else false

def matchRoute (q p : List E) : Bool :=
  check (fun a => nextIn a q) q.head? p

theorem runs (table : E → Option E) (p q : List E)
    (agree : ∀ a ∈ q, table a = nextIn a q) (distinct : q.Nodup) :
    check table q.head? p = true ↔ p = q := by
  induction q generalizing p with
  | nil =>
    cases p <;> simp [check]
  | cons x xs ih =>
    have no := (List.pairwise_cons.mp distinct).1
    have tail : ∀ a ∈ xs, table a = nextIn a xs := by
      intro a h
      have ne := no a h
      simpa only [nextIn, if_neg ne] using agree a (.tail x h)
    have first : table x = xs.head? := by
      simpa [nextIn] using agree x (.head _)
    cases p with
    | nil => simp [check]
    | cons a t =>
      by_cases h : x = a
      · subst a
        simpa [check,first] using ih t tail (List.pairwise_cons.mp distinct).2
      · have rev : a ≠ x := fun e => h e.symm
        simp [check,h,rev]

theorem recognized (q p : List E) (distinct : q.Nodup) :
    matchRoute q p = true ↔ p = q :=
  runs _ p q (fun _ _ => rfl) distinct

def responses (q : List E) : List (List E) → Nat
  | [] => 0
  | p :: t => (if matchRoute q p then 1 else 0) + responses q t

theorem counts (q : List E) (ps : List (List E)) (nd : q.Nodup) :
    responses q ps = ps.count q := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [responses,ih,List.count_cons]
    by_cases h : p = q
    · have a := (recognized q p nd).mpr h
      simp [h] at a
      simp [h,a,Nat.add_comm]
    · have n : ¬ matchRoute q p = true := fun k => h ((recognized q p nd).mp k)
      simp [n,h]

#print axioms runs
#print axioms recognized
#print axioms counts
end ParityDecoder

namespace ParityFactor
/-- Bit-vector addition, characters and the permutation used in the local probe. -/
def Bits : Nat → Type
 | 0 => Unit
 | n+1 => Bool × Bits n

def plus : {n : Nat} → Bits n → Bits n → Bits n
 | 0, _, _ => ()
 | _+1, (x,r), (y,s) => (x ^^ y, plus r s)

def dot : {n : Nat} → Bits n → Bits n → Bool
 | 0, _, _ => false
 | _+1, (x,r), (y,s) => (x && y) ^^ dot r s

def zero : (n : Nat) → Bits n
 | 0 => ()
 | n+1 => (false, zero n)

theorem transport {n : Nat} (c m a b : Bits n) :
    (dot a (plus c m) ^^ dot b m) = (dot a c ^^ dot (plus a b) m) := by
  have shift (x y z w : Bool) :
      ((x ^^ z) ^^ (y ^^ w)) = ((x ^^ y) ^^ (z ^^ w)) := by decide +revert
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨c,cs⟩ := c
    obtain ⟨m,ms⟩ := m
    obtain ⟨a,as'⟩ := a
    obtain ⟨b,bs⟩ := b
    simp only [dot,plus]
    rw [shift (a && (c ^^ m)) (b && m), ih cs ms as' bs]
    rw [shift (a && c) ((a ^^ b) && m)]
    have h (x y z u : Bool) : ((x && (y ^^ z)) ^^ (u && z)) =
       ((x && y) ^^ ((x ^^ u) && z)) := by decide +revert
    rw [h]

theorem cancels {n : Nat} (a b : Bits n) : plus a b = zero n ↔ a = b := by
  induction n with
  | zero => cases a; cases b; simp [plus,zero]
  | succ n ih =>
    obtain ⟨x,a⟩ := a
    obtain ⟨y,b⟩ := b
    change ((x ^^ y, plus a b) = (false, zero n)) ↔ (x,a) = (y,b)
    cases x <;> cases y <;> simp [ih]

#print axioms transport
#print axioms cancels
end ParityFactor
