import ClockFlow.PairPhysical

/-! Even wire swaps can be replaced by controlled two-site actions
when a contact can be used in either orientation. -/
noncomputable section
namespace ClockFlow.TwoSite
open Matrix Rungs Cells
variable {n : ℕ} {E : Links n}

theorem exchange_formula {i j : Fin n} (d : i≠j) :
    pull (exchange i j) =
    gate j (readAt i) toggle * gate i (readAt j) toggle * gate j (readAt i) toggle := by
  rw [toggle_pull,toggle_pull,pull_comp,pull_comp]
  congr 1
  funext s k
  by_cases a : k=i
  · subst k
    simp only [exchange,Equiv.swap_apply_left,change,readAt,away _ _ d,see]
    cases s i <;> cases s j <;> rfl
  by_cases b : k=j
  · subst k
    simp only [exchange,Equiv.swap_apply_right,change,readAt,see,away _ _ (Ne.symm d),
      away _ _ d]
    cases s i <;> cases s j <;> rfl
  simp only [exchange,Equiv.swap_apply_of_ne_of_ne a b,change,away _ _ a,away _ _ b]

inductive Controls (E : Links n) : Table n → Prop
  | one : Controls E 1
  | ctrl (i j : Fin n) (a : E i j) (h : i≠j) (U : Qubit) (r : Reversible U) :
      Controls E (gate j (readAt i) U)
  | mul {U V : Table n} (u : Controls E U) (v : Controls E V) : Controls E (U*V)

theorem without_swaps (symm : ∀ i j, E i j → E j i) (U : Table n) :
    Joint E U ↔ Controls E U := by
  constructor
  · intro g
    induction g with
    | one => exact Controls.one
    | controlled i j a h V r => exact Controls.ctrl _ _ a h _ r
    | mul _ _ a b => exact a.mul b
    | swap i j a =>
      by_cases e : i=j
      · subst j
        have g : exchange i i = id := by funext s k; simp [exchange]
        rw [g,pull_id]
        exact Controls.one
      rw [exchange_formula e]
      have p := Controls.ctrl i j a e toggle toggle_rev
      exact (p.mul (Controls.ctrl j i (symm _ _ a) (Ne.symm e) toggle toggle_rev)).mul p
  intro g
  induction g with
  | one => exact Joint.one
  | ctrl i j a h V r => exact Joint.controlled _ _ a h _ r
  | mul _ _ a b => exact a.mul b

end ClockFlow.TwoSite
