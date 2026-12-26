import Formal.ClockApparatusErrors

/-!
A finite timing reference places a quantitative upper
bound below the best coherent d-way success probability.
The loss vanishes when the second input is uniform.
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
variable (Q : Meter d (Flag.Window d)) (t : permitted r a φ ψ P Q)
variable (η : ℝ)

def charge (d : ℕ) (b : ℝ) :=
  2*b*meanLength d η*(d-1:ℝ)*a^2*(tilt d η)^4/(5*d)
def loss (d : ℕ) (b : ℝ) := charge a η d b / width r p a

theorem mean_pos : 0 < meanLength d η := by
  rw [mean_decomp]
  exact add_pos_of_pos_of_nonneg one_pos (correction_nn ..)

variable {b : ℝ}
theorem loss_pos (n : 2 ≤ d) (g : a ≠ 0) (z : η ≠ 0) (j : 0 < b) :
    0 < loss r p a η d b := by
  have k : 0 < (d:ℝ)-1 := sub_pos.mpr (by exact_mod_cast n)
  have u := mean_pos (d:=d) η
  have w := width_pos r p a g
  have o := length_pos d η
  rw [loss,charge,tilt]
  positivity

variable (g : a ≠ 0) (h₀ : 0 ≤ b) (h₁ : b ≤ 1)
include s h k t g h₀ h₁
theorem guessing (y : ZMod d) :
    Flag.guess Q η (left P d) (right P d) y b ≤ optimum d η b - loss r p a η d b := by
  have l := errors r p a φ ψ P s h k Q t η
  have v := width_pos r p a g
  have q := mul_le_mul_of_nonneg_left (show 2*((d:ℝ)-1)*a^2*tilt d η^4 / width r p a ≤
      d - Witness.score Q (rotated η) from (div_le_iff₀ v).mpr (by rwa [mul_comm _ (width ..)]))
    (mean_pos (d:=d) η).le
  have f := mul_le_mul_of_nonneg_left (q.trans (stability Q η)) h₀
  have n : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rw [Flag.interpolates _ _ _ _ _ h₀ h₁,chance_eq,Flag.optimum,Flag.ceiling,loss,charge]
  field_simp at f ⊢
  linarith only [f]

end ClockNetwork.Apparatus
