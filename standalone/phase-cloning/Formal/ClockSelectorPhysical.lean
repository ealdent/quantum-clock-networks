import Formal.ClockSelectorThreshold

/-!
The full wall model satisfies the required lower bound of
one per ring. It remains the free generator of the two banks.
The interaction now supplies a separate selection principle.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]
set_option synthInstance.maxSize 256

variable (e : (n:ZMod q) ≠ 0)
include e

theorem raw_lower {B : Type} [Fintype B] (f : Policy (Circle.graph n) B)
    (u : Wall.Space n q B → ℂ) : ∀ I : Fintype (Wall.Space n q B),
      @weight _ I u ≤ (@dot _ I u (Wall.H f u)).re := by
  let std : Fintype (Wall.Space n q B) := inferInstance
  intro I
  have h := Subsingleton.elim I std
  subst I
  exact (le_add_of_nonneg_right (Wall.nonneg f e u)).trans_eq (Wall.expectation f u).symm

theorem floor : Lower (ringOp n q) 1 := by
  intro u
  rw [one_mul]
  exact raw_lower e (rule n) u (inferInstance : Fintype (Basis n q))

theorem threshold {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 ≤ a) :
    IsLeast (values (standing e) a m) ((m:ℝ)*(2 + min a (spacing n))) ∧
    ((∀ u : Sides m (Basis n q) → ℂ, energy (standing e) a u ≤
      total (m+1) (spacing n) * weight u ↔
      ∃ c : ℂ, u = c • prepared (standing e) (m+1)) ↔ spacing n < a) ∧
    SymmetricOp (combined (standing e) a m) ∧
    Commute (parent (standing e) m) (freeEnergy (ringOp n q) m) :=
  ⟨minimum _ ring_sym (floor e) spacing_pos.le ha hm,
    selects_iff _ ring_sym (floor e) spacing_pos.le hm,
    combined_sym _ _ ring_sym _,parent_conserves _ ring_sym _⟩

local instance : Fact (2 < (6:ℕ)) := ⟨by decide⟩

omit e in
theorem six_selects {a : ℝ} :
    (∀ u : Sides 5 (Basis 6 4) → ℂ,
      energy sixBanks a u ≤ total 6 (spacing 6) * weight u ↔
        ∃ c : ℂ, u = c • prepared sixBanks 6) ↔ spacing 6 < a :=
  selects_iff sixBanks ring_sym (floor (by decide)) spacing_pos.le (by decide)

end ClockNetwork.Selection
