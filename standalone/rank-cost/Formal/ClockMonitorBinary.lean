import Formal.ClockMonitorPhysical

/-!
For two distinct offsets the largest yes-probability
contrast costs one normalized tolerance on the pointer,
or two when the completion flag is visible.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable (L : Model d X Y) (M : Test d Y) (r : Y → ℂ) (h : weight r = 1)
variable (b : ℝ) (z : 0 ≤ b) (see : Bool) (p q : Choice d)

def binary := (∀ c, Effect (M c)) ∧ (see = true ∨ M true = M false) ∧
  ∀ φ ψ : Source d, weight φ = 1 → weight ψ = 1 → safe L M φ ψ b
def contrast := |outcome L (watch M X) r p - outcome L (watch M X) r q|
def width := min 1 (if see then 2*b else b)

theorem difference : contrast L M r p q =
    |chance M r true (Event.lag p) - chance M r true (Event.lag q)|/5 := by
  rw [contrast,response,response,← sub_div,add_sub_add_left_eq_sub,abs_div,
    abs_of_pos (show (0:ℝ) < 5 by norm_num)]

include h z in
theorem max_contrast (a : binary L M b see) : contrast L M r p q ≤ width b see / 5 := by
  rw [difference]
  apply div_le_div_of_nonneg_right _ (show (0:ℝ) ≤ 5 by norm_num)
  have i := range M r a.1 h true (Event.lag p)
  have j := range M r a.1 h true (Event.lag q)
  let α : Source d := Meter.ket 0
  have u : weight α = 1 := ket_unit _
  have w := necessary L M r α α u u h a.1 b z (a.2.2 α α u u)
  refine le_min ?_ ?_
  · rw [abs_le]
    constructor <;> linarith only [i.1,i.2,j.1,j.2]
  by_cases v : see
  · rw [if_pos v,abs_le]
    obtain ⟨g₁,g₂⟩ := abs_le.mp (w 0 (Event.lag p))
    obtain ⟨f₁,f₂⟩ := abs_le.mp (w 0 (Event.lag q))
    constructor <;> linarith only [g₁,g₂,f₁,f₂]
  rw [if_neg v]
  have t := w (Event.lag q) (Event.lag p)
  simpa only [chance,a.2.1.resolve_left v] using t

end ClockNetwork.Monitor
