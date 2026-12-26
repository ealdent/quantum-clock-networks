import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Energies of a constraint, labelled by pairs (clock level, system
   level). A split without interaction exists for a labelling exactly
   when the energies are sums of a clock part and a system part. -/
namespace Sumset
variable {κ ι : Type*}

/-- **Rectangle rule.** Energies labelled by pairs are sums of a clock
    energy and a system energy exactly when opposite corners of every
    rectangle of labels have equal sums. -/
theorem additive_iff [Nonempty κ] [Nonempty ι] (e : κ → ι → ℝ) :
    (∃ (a : κ → ℝ) (b : ι → ℝ), ∀ i j, e i j = a i + b j) ↔
      ∀ i i' j j', e i j + e i' j' = e i j' + e i' j := by
  constructor
  · rintro ⟨a, b, h⟩ i i' j j'
    rw [h, h, h, h]; ring
  · intro r
    obtain ⟨i0⟩ := ‹Nonempty κ›
    obtain ⟨j0⟩ := ‹Nonempty ι›
    refine ⟨fun i => e i j0 - e i0 j0, fun j => e i0 j, fun i j => ?_⟩
    have := r i i0 j j0
    linarith

/-- The clock and system energies are fixed up to moving one constant
    from the clock to the system. -/
theorem unique (a a' : κ → ℝ) (b b' : ι → ℝ) (h : ∀ i j, a i + b j = a' i + b' j)
    (i0 : κ) (i : κ) (j : ι) :
    a' i = a i + (a' i0 - a i0) ∧ b' j = b j - (a' i0 - a i0) := by
  constructor
  · have := h i j; have := h i0 j; linarith
  · have := h i0 j; linarith

/-- **Four levels.** Four energies in increasing order belong to a
    two-level clock and a two-level system without interaction exactly
    when the outer two and the inner two have the same sum. -/
theorem four (e0 e1 e2 e3 : ℝ) :
    (∃ a0 a1 b0 b1 : ℝ, e0 = a0 + b0 ∧ e1 = a0 + b1 ∧ e2 = a1 + b0 ∧ e3 = a1 + b1) ↔
      e0 + e3 = e1 + e2 := by
  constructor
  · rintro ⟨a0, a1, b0, b1, h0, h1, h2, h3⟩
    linarith
  · intro h
    exact ⟨0, e2 - e0, e0, e1, by ring, by ring, by ring, by linarith⟩

/-- For four energies in increasing order, the three ways to pair them
    off reduce to one. Some labelling by two clock levels and two system
    levels is additive exactly when the outer two and the inner two have
    the same sum. -/
theorem sorted (e0 e1 e2 e3 : ℝ) (h01 : e0 ≤ e1) (h12 : e1 ≤ e2) (h23 : e2 ≤ e3) :
    (e0 + e1 = e2 + e3 ∨ e0 + e2 = e1 + e3 ∨ e0 + e3 = e1 + e2) ↔ e0 + e3 = e1 + e2 := by
  constructor
  · rintro (h | h | h) <;> linarith
  · intro h; exact Or.inr (Or.inr h)

/-- A physical space of dimension two, on which something can change,
    needs two different pairs of levels with the same total energy. For
    four levels this pins the spectrum to equal spacing with a doubled
    middle level. -/
theorem four_moving (e0 e1 e2 e3 : ℝ) :
    (∃ a0 a1 b0 b1 : ℝ, e0 = a0 + b0 ∧ e1 = a0 + b1 ∧ e2 = a1 + b0 ∧ e3 = a1 + b1 ∧
        a0 ≠ a1 ∧ a0 + b1 = a1 + b0) ↔
      e1 = e2 ∧ e0 + e3 = 2 * e1 ∧ e0 ≠ e1 := by
  constructor
  · rintro ⟨a0, a1, b0, b1, h0, h1, h2, h3, ne, deg⟩
    refine ⟨by linarith, by linarith, ?_⟩
    intro h
    apply ne
    linarith
  · rintro ⟨h12, hs, ne⟩
    refine ⟨0, e2 - e0, e0, e1, by ring, by ring, by ring, by linarith, ?_, by linarith⟩
    intro h
    apply ne
    linarith

#print axioms additive_iff
#print axioms unique
#print axioms four
#print axioms sorted
#print axioms four_moving
end Sumset
