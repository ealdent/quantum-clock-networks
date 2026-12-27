import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/- Spectra as finite lists with repetition and no order of presentation.
   `total A B` lists every sum of a clock energy from A and a system
   energy from B. It is the spectrum of a constraint without interaction.
   No dial and no labelling of the levels is given. -/
namespace Cancellation
open Multiset
variable {α : Type*} [Add α]

/-- All sums of a clock energy and a system energy, with repetition. -/
def total (A B : Multiset α) : Multiset α := B.bind fun b => A.map fun a => a + b

theorem mem_total {A B : Multiset α} {x : α} :
    x ∈ total A B ↔ ∃ b ∈ B, ∃ a ∈ A, a + b = x := by
  simp [total, Multiset.mem_bind, Multiset.mem_map]

theorem total_cons (A B : Multiset α) (b : α) :
    total A (b ::ₘ B) = A.map (fun a => a + b) + total A B := by
  simp [total, Multiset.cons_bind]

theorem card_total (A B : Multiset α) : card (total A B) = card B * card A := by
  induction B using Multiset.induction_on with
  | empty => simp [total]
  | cons b B ih => rw [total_cons, card_add, card_map, ih, card_cons, Nat.succ_mul, add_comm]

theorem exists_min (B : Multiset ℝ) (h : B ≠ 0) : ∃ m ∈ B, ∀ x ∈ B, m ≤ x := by
  induction B using Multiset.induction_on with
  | empty => exact absurd rfl h
  | cons b B ih =>
    by_cases z : B = 0
    · subst z
      exact ⟨b, by simp, by simp⟩
    · obtain ⟨m, hm, hmin⟩ := ih z
      rcases le_total b m with c | c
      · refine ⟨b, mem_cons_self b B, fun x hx => ?_⟩
        rcases mem_cons.mp hx with e | e
        · exact le_of_eq e.symm
        · exact le_trans c (hmin x e)
      · refine ⟨m, mem_cons_of_mem hm, fun x hx => ?_⟩
        rcases mem_cons.mp hx with e | e
        · rw [e]; exact c
        · exact hmin x e

theorem least (A B B' : Multiset ℝ) (h : total A B = total A B')
    {a0 b0 b0' : ℝ} (ha0 : a0 ∈ A) (hamin : ∀ x ∈ A, a0 ≤ x)
    (hbmin : ∀ x ∈ B, b0 ≤ x) (hb0' : b0' ∈ B') : b0 ≤ b0' := by
  have m : a0 + b0' ∈ total A B := by
    rw [h]; exact mem_total.mpr ⟨b0', hb0', a0, ha0, rfl⟩
  obtain ⟨b, hb, a, ha, e⟩ := mem_total.mp m
  have := hamin a ha
  have := hbmin b hb
  linarith

/-- **A finite clock fixes the law.** If two systems give the same total
    spectrum with the same nonempty clock spectrum, they have the same
    spectrum. -/
theorem cancel (A : Multiset ℝ) (hA : A ≠ 0) :
    ∀ (n : ℕ) (B B' : Multiset ℝ), card B = n → total A B = total A B' → B = B' := by
  have posA : 0 < card A := card_pos.mpr hA
  intro n
  induction n with
  | zero =>
    intro B B' hB h
    have c := congrArg card h
    rw [card_total, card_total, hB, zero_mul] at c
    have : card B' = 0 := by
      rcases Nat.eq_zero_or_pos (card B') with z | p
      · exact z
      · exact absurd c (Nat.ne_of_lt (Nat.mul_pos p posA))
    rw [card_eq_zero.mp hB, card_eq_zero.mp this]
  | succ n ih =>
    intro B B' hB h
    have c := congrArg card h
    rw [card_total, card_total] at c
    have cB' : card B' = n + 1 := by
      rw [← hB]; exact (Nat.eq_of_mul_eq_mul_right posA c).symm
    have nB : B ≠ 0 := by
      intro z; rw [z, card_zero] at hB; exact absurd hB (Nat.succ_ne_zero n).symm
    have nB' : B' ≠ 0 := by
      intro z; rw [z, card_zero] at cB'; exact absurd cB' (Nat.succ_ne_zero n).symm
    obtain ⟨a0, ha0, hamin⟩ := exists_min A hA
    obtain ⟨b0, hb0, hbmin⟩ := exists_min B nB
    obtain ⟨b0', hb0', hbmin'⟩ := exists_min B' nB'
    have e : b0 = b0' :=
      le_antisymm (least A B B' h ha0 hamin hbmin hb0')
        (least A B' B h.symm ha0 hamin hbmin' hb0)
    subst e
    have s1 : b0 ::ₘ B.erase b0 = B := cons_erase hb0
    have s2 : b0 ::ₘ B'.erase b0 = B' := cons_erase hb0'
    have h2 : total A (B.erase b0) = total A (B'.erase b0) := by
      have t := h
      rw [← s1, ← s2, total_cons, total_cons] at t
      exact add_left_cancel t
    have cE : card (B.erase b0) = n := by
      rw [card_erase_of_mem hb0, hB]; rfl
    rw [← s1, ← s2, ih (B.erase b0) (B'.erase b0) cE h2]

/-- The system spectrum is determined by the total spectrum and the clock
    spectrum. -/
theorem law (A B B' : Multiset ℝ) (hA : A ≠ 0) (h : total A B = total A B') : B = B' :=
  cancel A hA (card B) B B' rfl h

/-- Without the clock spectrum the division is not determined. Six
    equally spaced levels divide into two and three levels in two ways,
    with system gaps 2 and 1. -/
theorem two_ways :
    total ({0, 1} : Multiset ℤ) {0, 2, 4} = total ({0, 3} : Multiset ℤ) {0, 1, 2} := by
  decide

#print axioms mem_total
#print axioms total_cons
#print axioms card_total
#print axioms exists_min
#print axioms least
#print axioms cancel
#print axioms law
#print axioms two_ways
end Cancellation
