import Formal.ClockOverlapBoundary

/-! Remove even the choice of a particular pair of sites. Use the
old notebook's one-failed-bond sector. Each bond with a failure
requires exactly one mismatch at its ends. Only an enabled local
flag may differ. These are simultaneous local tests. -/
noncomputable section
namespace ClockNetwork.Overlap.RingPair
open Wire Resident Pair
open Resident.Ring (Mask Good gate back bad turn faults ahead)
variable {n : ℕ}

def atCell (r : Row n) (i : Fin n) :=
  (if r.1.flags i = r.2.flags i then r.1.cell i = r.2.cell i
   else gate r.1.flags i = true ∧ r.1.left i = r.2.left i ∧ r.1.right i = r.2.right i) ∧
  (bad r.1.flags i = true → Pair.split i (back i) r)

def Admitted (r : Row n) := Good r.1.flags ∧ ∀ i, atCell r i

theorem detected (h : 2 ≤ n) {r : Row n} {k : Fin n} (t : faults r.1.flags = {k}) :
    (∀ i, atCell r i) ↔ Pair.penalty k (back k) r = 0 := by
  have w (i : Fin n) : bad r.1.flags i = true ↔ i = k := by
    rw [← Ring.fault,t,Finset.mem_singleton]
  simp only [atCell,w,Ring.gate_iff h t,Pair.zero,consistent]
  constructor
  · intro a
    exact ⟨(a k).2 rfl,fun i => (a i).1⟩
  · rintro ⟨a,b⟩ i
    exact ⟨b i,fun e => e.symm ▸ a⟩

theorem possibilities (h : 2 ≤ n) (x y : Word n) :
    Admitted (x,y) ↔ Good x.flags ∧ (y = lift turn x ∨ y = lift turn.symm x) := by
  unfold Admitted
  refine and_congr_right fun u => ?_
  obtain ⟨k,t⟩ := Finset.card_eq_one.mp (show Good x.flags from u)
  have ne := Ne.symm (Ring.sep h k).1
  obtain ⟨p,q⟩ := Ring.on_fault h x.flags _ t
  rw [Ring.link,if_pos ((Ring.gate_iff h t _).mpr (Or.inl rfl))] at p
  rw [Ring.link,if_pos ((Ring.gate_iff h t _).mpr (Or.inr rfl))] at q
  rw [detected h (r := (x,y)) t,local_constraint h ne]
  simp only [lift,Equiv.coe_fn_mk,p,q,compareCell]

theorem reverse_good {a : Mask n} (t : Good a) : Good (turn.symm a) := by
  rw [Good,← Ring.count_turn (turn.symm a),Equiv.apply_symm_apply]
  exact t

theorem other (h : 2 ≤ n) {r : Row n} (t : Admitted r) :
    Admitted r.swap ∧ r.1.data = r.2.data := by
  obtain ⟨x,y⟩ := r
  obtain ⟨u,v⟩ := (possibilities h x y).mp t
  change Admitted (y,x) ∧ x.data = y.data
  rw [possibilities h]
  rcases v with rfl|rfl
  · exact ⟨⟨(Ring.count_turn _).trans u,Or.inr ((lift turn).symm_apply_apply x).symm⟩,rfl⟩
  · exact ⟨⟨reverse_good u,Or.inl ((lift turn).apply_symm_apply x).symm⟩,rfl⟩

/-- The reading uses just the two cells at a discrepancy. -/
theorem read (h : 2 ≤ n) {x y : Word n} (t : Admitted (x,y)) {i : Fin n}
    (ne : x.flags i ≠ y.flags i) :
    bad x.flags i = true ↔ y = lift turn x := by
  obtain ⟨u,v⟩ := (possibilities h x y).mp t
  rcases v with rfl|rfl
  · have a : bad x.flags i = true := by
      change x.flags i ≠ turn x.flags i at ne
      rw [Ring.turn_local] at ne
      split at ne
      · assumption
      · exact (ne rfl).elim
    exact iff_of_true a rfl
  · have m : turn.symm x.flags ≠ turn x.flags := Ne.symm (Ring.alternatives h _ u).2.2
    have p : bad x.flags i = false := by
      change x.flags i ≠ turn.symm x.flags i at ne
      have w := (t.2 i).1
      change (if x.flags i = turn.symm x.flags i then _ else _) at w
      rw [if_neg ne] at w
      rw [Ring.back_local] at ne
      split at ne
      · next k =>
        have g := w.1
        simpa [gate,k] using g
      · exact (ne rfl).elim
    exact iff_of_false (by simp [p]) (fun e => m (congrArg Word.flags e))

end ClockNetwork.Overlap.RingPair
