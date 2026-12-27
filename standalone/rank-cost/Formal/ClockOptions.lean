import Formal.ClockMint

/-!
A new symbol may carry either bit. Slide, forward write, reverse write
and no transition are disjoint cases on the full product alphabet.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

def Rise (z w : Basis n q) (i : ZMod n) :=
  z.1 = w.1 ∧ Wall.Write (table (coin w.2)) z.1 i z.2 w.2

def Drift (z w : Basis n q) :=
  z.2 = w.2 ∧ ∃ i, (Wall.Slide i z.1 w.1 ∨ Wall.Slide i w.1 z.1) ∧
    z.2 i = none ∧ z.2 (i+1) = none

variable {z w : Basis n q} {i j : ZMod n} {p : ZMod n → Bool}

omit [NeZero q] in
theorem Rise.unique (m : Rise z w i) (r : Rise z w j) : i = j :=
  one_change m.2.1 r.2.1

omit [NeZero q] in
theorem Rise.asymm (m : Rise z w i) (r : Rise w z j) : False :=
  not_back m.2.1 r.2.1

omit [NeZero q] in
theorem Rise.change (m : Rise z w i) : z.2 ≠ w.2 :=
  fun k => m.2.1.on ((congrFun k i).symm.trans m.2.1.1.1)

omit [NeZero q] in
theorem Drift.symm (m : Drift z w) : Drift w z := by
  obtain ⟨a,i,b,r,d⟩ := m
  exact ⟨a.symm,i,Or.symm b,a ▸ r,a ▸ d⟩

omit [NeZero q] in
theorem bond_iff :
    Wall.Bond (table p) z w ↔
    (∃ i, Rise z w i ∧ p i = coin w.2 i) ∨
    (∃ i, Rise w z i ∧ p i = coin z.2 i) ∨ Drift z w := by
  constructor
  · rintro (⟨a,i,b|b⟩|d)
    · exact .inl ⟨i,⟨a,(move_iff b.1).mpr rfl,b.2⟩,recovered b.1⟩
    · exact .inr (.inl ⟨i,⟨a.symm,(move_iff b.1).mpr rfl,a ▸ b.2⟩,recovered b.1⟩)
    · exact .inr (.inr d)
  rintro (⟨i,⟨a,b,r⟩,k⟩|⟨i,⟨a,b,r⟩,k⟩|d)
  · exact .inl ⟨a,i,.inl ⟨(move_iff b).mpr k,r⟩⟩
  · exact .inl ⟨a.symm,i,.inr ⟨(move_iff b).mpr k,a ▸ r⟩⟩
  · exact .inr d

omit [NeZero q] in
theorem Rise.at_bit (m : Rise z w i) :
    Wall.Bond (table p) z w ↔ p i = coin w.2 i := by
  rw [bond_iff]
  constructor
  · rintro (⟨j,r,a⟩|⟨j,r,_⟩|k)
    · rwa [m.unique r]
    · exact (m.asymm r).elim
    · exact (m.change k.1).elim
  exact fun k => .inl ⟨i,m,k⟩

end ClockNetwork.Fresh
