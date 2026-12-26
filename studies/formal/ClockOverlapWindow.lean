import Formal.ClockOverlapRealized

/-! Can local hard checks certify exactly the old pairs, while
leaving every physical register free on every old solution?
Three separated failures locally look like isolated failures. -/
noncomputable section
namespace ClockNetwork.Overlap.Window
open Resident Wire
open Pair (Row)
open RingPair (Admitted)
open Resident.Ring (Mask stripe Good turn back bad)
variable {n m : ℕ}

def covers (w : ℕ) (s i : Fin n) :=
  (s.val ≤ i.val ∧ i.val < s.val+w) ∨ i.val+n < s.val+w

def Agree (w : ℕ) (s : Fin n) (r t : Row n) := ∀ i, covers w s i →
    r.1.cell i = t.1.cell i ∧ r.2.cell i = t.2.cell i

/-- Separate pass/fail checks. A site can have its own rule, and
can inspect even the hidden parts of both banks inside its window. -/
def Tests (n w : ℕ) := ∃ f : Fin n → Row n → Prop,
  (∀ s r t, Agree w s r t → f s r → f s t) ∧ (∀ r, Admitted r ↔ ∀ s, f s r)

def triple (m : ℕ) : Mask n := fun i => decide (i.val < m ∨ 2*m ≤ i.val)

def pair (x : Word n) (a : Mask n) : Row n :=
  ({x with flags := a},{x with flags := turn a})

theorem legal (h : 2 ≤ n) (x : Word n) (a : Mask n) :
    Admitted (pair x a) ↔ Good a := by
  rw [pair,RingPair.possibilities h]
  exact and_iff_left (Or.inl rfl)

theorem illegal (u : 0 < m) (v : 3*m ≤ n) : ¬Good (triple m : Mask n) := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨m,by omega⟩
  have a : bad (triple m) i = true := by
    simp [i,bad,back,triple,u]; omega
  have b : bad (triple m) j = true := by
    simp [j,bad,back,triple,u.ne',show ¬2*m ≤ m by omega,show m-1 < m by omega]
  intro k
  obtain ⟨f,t⟩ := Finset.card_eq_one.mp (show (Ring.faults (triple m : Mask n)).card = 1 from k)
  rw [← Ring.fault,t,Finset.mem_singleton] at a b
  exact u.ne (congrArg Fin.val (a.trans b.symm))

theorem sample (u : 0 < m) (v : 3*m ≤ n) (s : Fin n) :
    ∃ a : Mask n, Good a ∧ ∀ i, covers m s i →
      a i = triple m i ∧ a (back i) = triple m (back i) := by
  have single (b : Bool) (k : Fin n) : Good (stripe b k.val : Mask n) :=
    Finset.card_eq_one.mpr ⟨k,Ring.sole b k⟩
  by_cases first : 0 < s.val ∧ s.val ≤ m
  · refine ⟨_,single true ⟨m,by omega⟩,fun i e => ?_⟩
    simp only [covers] at e
    simp [stripe,triple,back,show i.val ≠ 0 by omega]
    omega
  by_cases second : m < s.val ∧ s.val ≤ 2*m
  · refine ⟨_,single false ⟨2*m,by omega⟩,fun i e => ?_⟩
    simp only [covers] at e
    simp [stripe,triple,back,show i.val ≠ 0 by omega,show ¬i.val < m by omega,
      show ¬i.val-1 < m by omega]
    constructor <;> apply Bool.eq_iff_iff.mpr <;> simp
  refine ⟨_,single false ⟨0,by omega⟩,fun i e => ?_⟩
  simp only [covers] at e
  by_cases c : i.val = 0 <;> simp [stripe,triple,back,c] <;> omega

theorem copy (x : Word n) (a b : Mask n) (i : Fin n) (h : a i = b i) :
    ({x with flags := a} : Word n).cell i = ({x with flags := b} : Word n).cell i := by
  simp [Word.cell,Word.record,Word.data,Word.input,Word.source,Word.relay,
    Ring.world,see,hide,h]

theorem fooled (u : 0 < m) (v : 3*m ≤ n) (x : Word n) (s : Fin n) :
    ∃ r, Admitted r ∧ Agree m s r (pair x (triple m)) := by
  obtain ⟨a,t,e⟩ := sample u v s
  refine ⟨pair x a,(legal (by omega) _ _).mpr t,fun i l => ?_⟩
  obtain ⟨p,q⟩ := e i l
  exact ⟨copy x _ _ i p,copy x _ _ i (by simp [turn,q])⟩

theorem short (u : 0 < m) (v : 3*m ≤ n) : ¬Tests n m := by
  let x : Word n := ⟨triple m,false,triple m,triple m,triple m⟩
  rintro ⟨f,k,t⟩
  apply illegal u v
  apply (legal (by omega) x _).mp
  apply (t _).mpr
  intro s
  obtain ⟨r,p,q⟩ := fooled u v x s
  exact k _ _ _ q ((t _).mp p s)

end ClockNetwork.Overlap.Window
