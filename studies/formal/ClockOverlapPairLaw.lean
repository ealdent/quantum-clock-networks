import Formal.ClockOverlapBonds

/-! A local Hamiltonian for two copies of the wire device. At the
probe interchange the two flag comparisons on one side. There are
no signs or chosen amplitudes in its terms. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open Wire Resident Finset
variable {n : ℕ} {i j : Fin n}

theorem derived (h : 2 ≤ n) (ne : i ≠ j) (x y : Word n) :
    penalty i j (x,y) = 0 ↔ lift (quarter i j) x = y ∨ (lift (quarter i j)).symm x = y := by
  rw [local_constraint h ne]
  rcases sides i j ne x.flags with ⟨⟨p,q⟩,_⟩|⟨⟨p,q⟩,_⟩ <;>
    simp [lift,compareCell,p,q,eq_comm,or_comm]

def cross (i j : Fin n) := relabel (Equiv.swap i j)

theorem twice (i j : Fin n) (p : Knob n) : cross i j (cross i j p) = p := by
  obtain ⟨k,_|b⟩ := p <;> simp [cross,relabel]

def coupled (i j : Fin n) : Law (Row n) (Knob n) where
  cost := penalty i j
  move p z := (compareCell p z.1,compareCell (cross i j p) z.2)
  twice p z := Prod.ext ((device n).twice p z.1) ((device n).twice (cross i j p) z.2)

theorem compatible (i j : Fin n) (p : Knob n) (x : Word n) :
    lift (quarter i j) (compareCell p x) = compareCell (cross i j p) (lift (quarter i j) x) := by
  obtain ⟨d,_|(_|_)⟩ := p
  · simp only [lift,compareCell,quarter,cross,relabel,Equiv.coe_fn_mk,Word.mk.injEq,and_true,if_true]
    funext k
    have e : Equiv.swap i j k = d ↔ k = Equiv.swap i j d :=
      (Equiv.swap i j).apply_eq_iff_eq_symm_apply
    simp only [StillGround.flip,e]
    split <;> simp
  · rfl
  · rfl

theorem flip_side (i j : Fin n) (p : Knob n) (z : Row n) :
    ((coupled i j).move p z).swap = (coupled i j).move (cross i j p) z.swap := by
  simp [coupled,twice]

theorem symmetric_cost (i j : Fin n) (z : Row n) :
    penalty i j z.swap = penalty i j z := by
  unfold penalty
  have e : split i j z.swap = split i j z := by simp [split,eq_comm]
  rw [e]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp [consistent,eq_comm]

theorem neutral (i j : Fin n) (f : Double (Word n)) :
    (coupled i j).H (f ∘ Prod.swap) = (coupled i j).H f ∘ Prod.swap := by
  funext z
  rw [Law.H,Function.comp_apply,Function.comp_apply,Law.H,
    show (coupled i j).cost z.swap = (coupled i j).cost z from symmetric_cost i j z]
  congr 1
  rw [← Equiv.sum_comp (cross i j) (fun p => (coupled i j).P p f z.swap)]
  exact sum_congr rfl fun p _ => by simp only [Law.P,Function.comp_apply,flip_side]

end ClockNetwork.Overlap.Pair
