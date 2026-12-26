import Formal.ClockOverlapGuard

/-! The two symmetries commute even with each individual comparison,
preserve the penalty everywhere and preserve every allowed ground
wave. On each allowed row each uses exactly one local comparison. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open Wire Resident Finset Classical
variable {n : ℕ} {i j k : Fin n}

theorem unchanged_price (h : 2 ≤ n) (ne : i ≠ j) (a : k = i ∨ k = j)
    (r : Row n) (t : ready i j r) :
    penalty i j ((coupled i j).move (k,none) r) = penalty i j r := by
  have u := stable_guard i j (k,none) r |>.mpr t
  have d : split i j ((coupled i j).move (k,none) r) ↔ split i j r := by
    have l : ∀ x y z w : Bool,
        (decide ((!x) = y) ≠ decide (z = !w) ↔ decide (x = y) ≠ decide (z = w)) ∧
        (decide (x = !y) ≠ decide ((!z) = w) ↔ decide (x = y) ≠ decide (z = w)) := by decide
    rcases a with rfl|rfl
    · simpa only [split,coupled,cross,relabel,flag_comparison,Equiv.coe_fn_mk,if_true,
        Equiv.swap_apply_left,StillGround.flip,if_neg ne,if_neg (Ne.symm ne)]
        using (l (r.1.flags k) (r.2.flags k) (r.1.flags j) (r.2.flags j)).1
    · simpa only [split,coupled,cross,relabel,flag_comparison,Equiv.coe_fn_mk,if_true,
        Equiv.swap_apply_right,StillGround.flip,if_neg ne,if_neg (Ne.symm ne)]
        using (l (r.1.flags i) (r.2.flags i) (r.1.flags k) (r.2.flags k)).2
  simp only [penalty,d]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  by_cases b : l = i
  · subst l; simp [accepts t.1 (Or.inl rfl : i = i ∨ i = j),accepts u.1 (Or.inl rfl : i = i ∨ i = j)]
  by_cases c : l = j
  · subst l; simp [accepts t.2 (Or.inr rfl : j = i ∨ j = j),accepts u.2 (Or.inr rfl : j = i ∨ j = j)]
  have g : l ≠ k := by rcases a with rfl|rfl <;> assumption
  have f : l ≠ (cross i j (k,none)).1 := by
    rcases a with rfl|rfl <;> simp [cross,relabel,b,c]
  have x := here h (k,none) r.1 l g
  have y := here h (cross i j (k,none)) r.2 l f
  simp only [consistent,coupled,x,y,((cell_iff _ _ _).mp x).1,((cell_iff _ _ _).mp y).1]
  simp [b,c]

def optional (i j k : Fin n) (r : Row n) :=
  if ready i j r then (coupled i j).move (k,none) r else r

theorem involution (i j k : Fin n) : Function.Involutive (optional i j k) := by
  intro r
  by_cases t : ready i j r <;> simp [optional,t,stable_guard,(coupled i j).twice (k,none) r]

theorem local_commute (k : Fin n) (p : Knob n) (x : Word n) :
    compareCell (k,none) (compareCell p x) = compareCell p (compareCell (k,none) x) := by
  obtain ⟨l,_|(_|_)⟩ := p
  · simp only [flag_comparison,Word.mk.injEq,and_true]
    funext d
    simp only [StillGround.flip]
    split_ifs <;> rfl
  · rfl
  · rfl

theorem commutes (i j k : Fin n) (p : Knob n) (r : Row n) :
    optional i j k ((coupled i j).move p r) = (coupled i j).move p (optional i j k r) := by
  rw [optional,optional]
  simp only [stable_guard]
  split
  · exact Prod.ext (local_commute k p r.1) (local_commute (Equiv.swap i j k) (cross i j p) r.2)
  · rfl

end ClockNetwork.Overlap.Pair
