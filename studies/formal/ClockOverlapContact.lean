import Formal.ClockOverlapSeam

/-! A two-cell comparison on the supported words. Toggle a flag in
one bank and a neighbouring flag in the other. At least one of the
two cells must exhibit a discrepancy between the banks. -/
noncomputable section
namespace ClockNetwork.Overlap.RingPair
open Wire Resident
open Pair (Row)
open Resident.Ring (turn ahead back faults Mask Good bad)
variable {n : ℕ} {x y z : Word n}

def localPair (r t : Row n) :=
  ∃ i j, (j = ahead i ∨ i = ahead j) ∧
    (r.1.flags i ≠ r.2.flags i ∨ r.1.flags j ≠ r.2.flags j) ∧
      t.1 = compareCell (i,none) r.1 ∧ t.2 = compareCell (j,none) r.2

def touch (r t : Row n) := localPair r t ∨ localPair t r
def both (e : Mask n ≃ Mask n) := (lift e).prodCongr (lift e)

theorem swap (r t : Row n) (a : localPair r t) : localPair r.swap t.swap := by
  obtain ⟨i,j,p,q,u,v⟩ := a
  exact ⟨j,i,p.symm,q.symm.imp Ne.symm Ne.symm,v,u⟩

theorem partner (h : 2 ≤ n) (t : Admitted (x,y)) {i : Fin n} (d : x.flags i ≠ y.flags i) :
    y = compareCell (i,none) x := by
  obtain ⟨k,p⟩ := Finset.card_eq_one.mp (show Good x.flags from t.1)
  have a := (detected h (r := (x,y)) p).mp t.2
  rcases (Pair.local_constraint h (Ne.symm (Ring.sep h k).1) x y).mp a with rfl|rfl
  · have e : i = k := by by_contra e; simp [compareCell,StillGround.flip,e] at d
    rw [e]
  · have e : i = back k := by by_contra e; simp [compareCell,StillGround.flip,e] at d
    rw [e]

theorem no_return (h : 2 ≤ n) (t : Admitted (x,y)) (u : Admitted (y,z)) (ne : z ≠ x) :
    (y,z) = both turn (x,y) ∨ (y,z) = both turn.symm (x,y) := by
  rcases (possibilities h x y).mp t with ⟨_,p|p⟩ <;>
    rcases (possibilities h y z).mp u with ⟨_,q|q⟩
  · exact Or.inl (Prod.ext p q)
  · exact (ne (q.trans (p.symm ▸ (lift turn).symm_apply_apply x))).elim
  · exact (ne (q.trans (p.symm ▸ (lift turn).apply_symm_apply x))).elim
  · exact Or.inr (Prod.ext p q)

theorem forced (h : 2 ≤ n) {r s : Row n} (t : Admitted r) (u : Admitted s) (a : localPair r s) :
    s = both turn r ∨ s = both turn.symm r := by
  obtain ⟨x,y⟩ := r
  obtain ⟨z,w⟩ := s
  obtain ⟨i,j,p,d,l,v⟩ := a
  have ne : i ≠ j := by
    rcases p with rfl|rfl
    · exact Ne.symm (Ring.sep h _).2
    · exact (Ring.sep h _).2
  have q : ¬ (z = y ∧ w = x) := by
    rintro ⟨rfl,rfl⟩
    change z = compareCell (i,none) w at l
    change w = compareCell (j,none) z at v
    have e := congrArg (fun a : Word n => a.flags i) l
    rw [v] at e
    simp [compareCell,StillGround.flip,ne] at e
  change z = compareCell (i,none) x at l
  change w = compareCell (j,none) y at v
  rcases d with d|d
  · have e := l.trans (partner h t d).symm
    clear l
    subst z
    exact no_return h t u (fun e => q ⟨rfl,e⟩)
  · have e := v.trans (partner h (other h t).1 (Ne.symm d)).symm
    clear v
    subst w
    exact (no_return h (other h t).1 (other h u).1 (fun e => q ⟨e,rfl⟩)).imp
      (fun g => congrArg Prod.swap g) (fun g => congrArg Prod.swap g)

end ClockNetwork.Overlap.RingPair
