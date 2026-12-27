import Formal.ClockCycleProbeScore

/-!
The two calibrated calendars have opposite real cyclic traces. A single joint test sees the sign, while all three cycle sectors are blind to order on either calendar.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleProbe
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}

open DateEdges (dates)
variable {n : ℕ} {x : ℝ} {l m r : Fin (n+1)}

theorem calendar (p : 0 < n) (a : -1 ≤ x) (b : x < n)
    (e : l ≠ m) (f : m ≠ r) (g : r ≠ l) :
    read 1 (dates n x l) (dates n x m) (dates n x r) =
      (1 + 2 * (DateTriple.factor n x)^3)/3 ∧
    ∀ z, read z (dates n x r) (dates n x m) (dates n x l) =
      read z (dates n x l) (dates n x m) (dates n x r) := by
  have h := (DateEdges.physical p a b).2.2
  constructor
  · rw [real_part (h l).1 (h m).1 (h r).1,phase,DateTriple.triangle p a b e f g,
      Complex.ofReal_re]
  intro z
  apply constant (h l).1 (h m).1 (h r).1
  rw [phase,DateTriple.triangle p a b e f g,Complex.ofReal_im]

theorem sign_score (p : 1 < n) (a : 0 < x) (b : x ≤ 1)
    (e : l ≠ m) (f : m ≠ r) (g : r ≠ l) :
    (read 1 (dates n x l) (dates n x m) (dates n x r) + 1 -
      read 1 (dates n (-x) l) (dates n (-x) m) (dates n (-x) r))/2 =
      1/2 + 2 * (DateTriple.factor n x)^3/3 ∧
    1/2 < 1/2 + 2 * (DateTriple.factor n x)^3/3 := by
  have w : 0 < n := by omega
  obtain ⟨⟨c,d⟩,⟨h,i⟩⟩ := DateTriple.signs p a b
  rw [(calendar w c d e f g).1,(calendar w h i e f g).1,DateTriple.odd]
  constructor
  · ring
  have t := DateTriple.positive w a
  exact lt_add_of_pos_right _ (by positivity)

end ClockNetwork.CycleProbe
