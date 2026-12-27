import Formal.ClockApparatusIdle

/-!
Any outcome that changes strongly between two different
choices has to distinguish the two orthogonal modes. This
forces a loss inversely proportional to available variance.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Offset Flag
variable (r : Reference Y) (p : Offset.Top) (a : ℝ) (φ ψ : Source d)
variable {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)
variable {m : ℕ} [NeZero m] (Q : Meter m (Flag.Window d)) (t : permitted r a φ ψ P Q)
variable (η : ℝ)
def binaryLoss := 2*a^2*(η/factor η)^4 / width r p a

theorem binaryLoss_pos (g : a ≠ 0) (z : η ≠ 0) : 0 < binaryLoss r p a η := by
  have n := factor_pos η
  have w := width_pos r p a g
  unfold binaryLoss
  positivity

include s h k t
theorem mode_bound (l : ZMod m) (i j : ZMod d) (ne : i ≠ j) (g : a ≠ 0) :
    expect Q l (plusMode η i j) - expect Q l (minusMode η i j) ≤ 1 - binaryLoss r p a η := by
  have y := budget r p a φ ψ P s h k Q t l _ _
    (plusMode_unit η i j ne) (minusMode_unit η i j ne)
  rw [link_modes,mul_comm (width ..),← div_le_iff₀ (width_pos r p a g)] at y
  unfold binaryLoss
  linarith only [y]

theorem event (l : ZMod m) (x z y : ZMod d) (ne : x ≠ z) {b : ℝ}
    (h₀ : 0 ≤ b) (h₁ : b ≤ 1) (g : a ≠ 0) :
    |impact (left P d) (right P d) η x z y b Q l| ≤
      b*factor η/5 * (1 - binaryLoss r p a η) := by
  have nd : x-y ≠ z-y := fun t => ne (sub_left_inj.mp t)
  rw [affine _ _ _ _ _ _ h₀ h₁,distinguish,← mul_assoc,← mul_div_assoc,
    abs_mul,abs_of_nonneg (show 0 ≤ b*factor η/5 by have := factor_pos η;positivity)]
  have := factor_pos η
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) (by positivity)
  · have f := mode_bound r p a φ ψ P s h k Q t η l _ _ (Ne.symm nd) g
    rw [Flag.reverse] at f ⊢
    linarith only [f]
  exact mode_bound r p a φ ψ P s h k Q t η l _ _ nd g

end ClockNetwork.Apparatus
