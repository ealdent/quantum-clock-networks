import Formal.ClockOverlapAllBanks

/-! The same full stack can resolve a question open on a proposed
poorer stack or already resolved on a proposed richer stack.
These are static alignments, not allowed one-bank transitions. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

variable [NeZero m]

def pages (x : Word n) (d : ℕ) : Line n m := fun k => page x (d+k.val)

theorem prefix_union (x : Word n) (d : ℕ) :
    allFlags (pages (m := m) x d) = Ring.stripe true (d+(m-1)) := by
  funext i
  have e : exposed (pages (m := m) x d) i ↔ i.val < d+(m-1) := by
    constructor
    · rintro ⟨k,t⟩
      simp only [pages,page,Ring.stripe] at t
      split at t <;> first | omega | contradiction
    · intro p
      have := NeZero.pos m
      exact ⟨⟨m-1,by omega⟩,by simp [pages,page,Ring.stripe,p]⟩
  simp [allFlags,e,Ring.stripe]

theorem align [NeZero n] (h : 2 ≤ n) (l : 2 ≤ m)
    (x : Word n) (d : ℕ) (k : d+m ≤ n+1) :
    Valid (pages (m := m) x d) ∧ label (pages (m := m) x d) = true := by
  have a : Good (page x d).flags := by
    let i : Fin n := ⟨d,by omega⟩
    change (Ring.faults (Ring.stripe true i.val : Mask n)).card = 1
    rw [Ring.sole,Finset.card_singleton]
  have aux (i : ℕ) (t : i < m) : (face true)^[i] (page x d) = page x (d+i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      exact page_turn h x (d+i) (by omega)
  have r : pages (m := m) x d = layout true (page x d) :=
    funext fun j => (aux j j.isLt).symm
  rw [r]
  exact ⟨works h a _,(laid_out h a true (show 0+1 < m from l)).2⟩

omit [NeZero m] in
theorem common (h : 2 ≤ n) (x : Word n) (d : ℕ) (k : d+m ≤ n) (j : Fin m) :
    pages x (d+1) j = face true (pages x d j) := by
  unfold pages
  rw [show d+1+j.val = d+j.val+1 by omega]
  exact (page_turn h x (d+j.val) (by omega)).symm

theorem shorter [NeZero n] (h : 2 ≤ n) (l : 2 ≤ m) (r : m < n) (x : Word n) :
    let u := pages (m := m) x 0
    let v := pages (m := m) x 1
    let w := pages (m := m) x 2
    let i : Fin n := ⟨m-1,by omega⟩
    Valid u ∧ Valid v ∧ Valid w ∧ label u = label v ∧ label v = label w ∧
    (∀ k, v k = face true (u k) ∧ w k = face true (v k)) ∧
    Acquired u v x.data i ∧ ¬ Acquired w v x.data i ∧ ¬ Acquired v v x.data i := by
  obtain ⟨a,da⟩ := align h l x 0 (by omega)
  obtain ⟨b,db⟩ := align h l x 1 (by omega)
  obtain ⟨c,dc⟩ := align h l x 2 (by omega)
  let i : Fin n := ⟨m-1,by omega⟩
  refine ⟨a,b,c,da.trans db.symm,db.trans dc.symm,
    fun k => ⟨common h x 0 (by omega) k,common h x 1 (by omega) k⟩,?_,?_,?_⟩
  · rw [acquisition,prefix_union,prefix_union,Nat.zero_add,
      show 1+(m-1) = i.val+1 by simp [i,Nat.add_comm],← Ring.flip_stripe true i]
    exact (information _ i (by simp [i,Ring.stripe]) _).mpr
      ⟨⟨m,r⟩,by simp [i,Fin.ext_iff]; omega,by simp [Ring.stripe]⟩
  · rw [acquisition,prefix_union]
    exact fun t => t.2.1 ((knows_iff _ _ _).mpr
      (Or.inl (by simp [Ring.stripe,show m-1 < 2+(m-1) by omega])))
  · rw [acquisition]
    exact fun t => t.2.1 t.2.2

end ClockNetwork.Overlap.Stack
