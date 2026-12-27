import Formal.ClockStorageGrid

/-!
Combine all visible shifts with the same reference. A perfect reading
would require arbitrarily many occupied energy values.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

variable {H P : Operator X} (L : Z → Link H P)
def bill := ∑ j, (L j).factor
def independent := Independent (fun j => (L j).gap)
theorem bill_nn : 0 ≤ bill L := sum_nonneg (fun j _ => (L j).nonneg)

variable {r : Reference Y} (B : Reservoir.Basis r.law I)
variable (s : SymmetricOp H) (b : Sharp P) (g : independent L)
include s b g
theorem required {ε : ℝ} (l : 0 ≤ ε) (z : reads H P r ε) (n : ℕ) :
    ((n:ℝ)+1)^Fintype.card Z * (1 - (n:ℝ)*(bill L*Real.sqrt ε)) ≤
      ((law r B).footprint.card:ℝ) := by
  rw [bill,sum_mul]
  exact points g (fun j => (L j).displacement B s b l z)
    (fun j => mul_nonneg (L j).nonneg (Real.sqrt_nonneg _)) n

omit g in
theorem exact_obstruction (h : Link H P) (e : h.gap ≠ 0) : ¬ reads H P r 0 := by
  have w : Independent (fun _ : Unit => h.gap) := by
    intro f k i
    simp only [Fintype.sum_unique] at k
    have a := (mul_eq_zero.mp k).resolve_right e
    cases i
    exact_mod_cast a
  intro z
  let M := (law r (Reservoir.energyBasis r.herm)).footprint.card
  have a := required (fun _ : Unit => h) (Reservoir.energyBasis r.herm) s b w le_rfl z M
  simp only [Fintype.card_unit,pow_one,Real.sqrt_zero,mul_zero,sub_zero,mul_one] at a
  exact (by linarith : ¬ ((M:ℝ)+1 ≤ M)) a

end ClockNetwork.Storage
