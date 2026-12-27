import Formal.ClockOverlapOrbit

/-! Do not stipulate a joint wave or a map between two copies.
At a neighbouring pair of sites require exactly one discrepancy
between flags. Elsewhere compare the physical cells directly.
At the discrepant site require only equality of the two visible pads. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open Wire Resident Finset Classical
variable {n : ℕ} {i j : Fin n}

abbrev Row (n : ℕ) := Word n × Word n

def consistent (i j : Fin n) (r : Row n) (k : Fin n) :=
  if r.1.flags k = r.2.flags k then r.1.cell k = r.2.cell k
  else (k = i ∨ k = j) ∧ r.1.left k = r.2.left k ∧ r.1.right k = r.2.right k

def split (i j : Fin n) (r : Row n) :=
  decide (r.1.flags i = r.2.flags i) ≠ decide (r.1.flags j = r.2.flags j)

def penalty (i j : Fin n) (r : Row n) :=
  (if split i j r then 0 else 1) + ∑ k, (if consistent i j r k then 0 else 1 : ℕ)

theorem zero (i j : Fin n) (r : Row n) :
    penalty i j r = 0 ↔ split i j r ∧ ∀ k, consistent i j r k := by
  rw [penalty,Nat.add_eq_zero,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp

theorem match_one (h : 2 ≤ n) (i : Fin n) (x y : Word n) :
    y = compareCell (i,none) x ↔ One i x y ∧ x.flags i ≠ y.flags i ∧
      x.left i = y.left i ∧ x.right i = y.right i := by
  constructor
  · rintro rfl
    exact ⟨fun j t => (here h (i,none) x j t).symm,by simp [compareCell,StillGround.flip]⟩
  · rintro ⟨t,d,l,r⟩
    obtain ⟨b,g,s⟩ := (one_iff h _ _ _).mp t
    apply same_body h
    intro k
    by_cases e : k = i
    · subst k
      have a : y.flags i = !x.flags i := by
        cases u : x.flags i <;> cases v : y.flags i <;> simp [u,v] at d ⊢
      simp [cell_iff,compareCell,StillGround.flip,b,g,l,r,a]
    · exact (t k e).symm.trans (here h (i,none) x k e).symm

theorem local_constraint (h : 2 ≤ n) (ne : i ≠ j) (x y : Word n) :
    penalty i j (x,y) = 0 ↔ y = compareCell (i,none) x ∨ y = compareCell (j,none) x := by
  rw [zero]
  constructor
  · rintro ⟨s,t⟩
    simp only [split] at s
    simp only [consistent] at t
    by_cases p : x.flags i = y.flags i
    · have q : x.flags j ≠ y.flags j := by intro q; simp [p,q] at s
      refine Or.inr ((match_one h _ _ _).mpr ⟨?_,q,((if_neg q).mp (t j)).2⟩)
      intro k g
      have z := t k
      split at z
      · exact z
      · next d => exact (d (z.1.resolve_right g ▸ p)).elim
    · have q : x.flags j = y.flags j := by by_contra q; simp [p,q] at s
      refine Or.inl ((match_one h _ _ _).mpr ⟨?_,p,((if_neg p).mp (t i)).2⟩)
      intro k g
      have z := t k
      split at z
      · exact z
      · next d => exact (d (z.1.resolve_left g ▸ q)).elim
  · rintro (rfl|rfl)
    · refine ⟨by simp [split,compareCell,StillGround.flip,Ne.symm ne],fun k => ?_⟩
      by_cases e : k = i
      · subst k; simp [consistent,compareCell,StillGround.flip]
      · have eq : x.flags k = (compareCell (i,none) x).flags k := by simp [compareCell,StillGround.flip,e]
        exact (if_pos eq).mpr (here h (i,none) x k e).symm
    · refine ⟨by simp [split,compareCell,StillGround.flip,ne],fun k => ?_⟩
      by_cases e : k = j
      · subst k; simp [consistent,compareCell,StillGround.flip]
      · have eq : x.flags k = (compareCell (j,none) x).flags k := by simp [compareCell,StillGround.flip,e]
        exact (if_pos eq).mpr (here h (j,none) x k e).symm

end ClockNetwork.Overlap.Pair
