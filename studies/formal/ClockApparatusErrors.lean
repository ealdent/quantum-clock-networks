import Formal.ClockApparatusNear
import Formal.ClockApparatusBinary

/-!
Compare each direction to direction zero. All incorrect
reports on that direction sum to its error probability.
This charges all d guesses exactly once.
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
include s h k t

theorem per_label (i : ZMod d) :
    2*a^2*(tilt d η)^4 - (if i=0 then 2*a^2*(tilt d η)^4 else 0) ≤
      width r p a * (1 - expect Q i (rotated η i) + expect Q i (rotated η 0) -
        (if i=0 then 1 else 0)) := by
  by_cases b : i = 0
  · rw [if_pos b,if_pos b,b]
    exact le_of_eq (by ring)
  have g (j : ZMod d) : dot (rotated η j) (rotated η j) = 1 := by
    rw [orthogonal,if_pos rfl]
  have e := budget r p a φ ψ P s h k Q t i _ _ (g i) (g 0)
  rw [link_axes] at e
  rw [if_neg b,if_neg b,sub_zero,sub_zero]
  exact e

theorem errors :
    2*(d-1:ℝ)*a^2*(tilt d η)^4 ≤
      width r p a * (d - Witness.score Q (rotated η)) := by
  have g : ∑ i, expect Q i (rotated η (0:ZMod d)) = 1 := by
    simp only [Flag.expect,← Complex.re_sum,Q.total,orthogonal,if_true,Complex.one_re]
  have x := sum_le_sum (s:=univ) fun i _ => per_label r p a φ ψ P s h k Q t η i
  rw [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',if_pos (mem_univ _),
    ← mul_sum,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,g,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,sum_ite_eq',if_pos (mem_univ _)] at x
  unfold Witness.score
  simp only [Flag.expect] at x
  linarith only [x]

end ClockNetwork.Apparatus
