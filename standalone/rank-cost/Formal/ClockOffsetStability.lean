import Formal.ClockOffsetPinned

/-!
Preparation error is bounded by the energy divided by
a universal positive constant, on the full Hilbert space.
The subtracted multiple that fixes the start amplitude
need not be the orthogonal projection coefficient.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection
theorem best_subtraction (w u : X → ℂ) (c : ℂ) (e : weight w = 1) :
    weight u - Complex.normSq (dot w u) ≤ weight (u-c • w) := by
  have r : removed w (u-c • w) = removed w u := by
    rw [removed,removed,dot_sub_r,dot_scale_r,dot_self,e,Complex.ofReal_one,mul_one,sub_smul]
    abel
  rw [← removed_mass w u e,← r,removed_mass w _ e]
  exact sub_le_self _ (Complex.normSq_nonneg _)

variable (A B : Family (ZMod d) X) (φ ψ : Source d) (u : Space d X → ℂ)
variable (h : weight φ = 1) (k : weight ψ = 1)
include h k

theorem shift_energy (c : ℂ) :
    energy A B φ ψ (u-c • prepare A B φ ψ) = energy A B φ ψ u := by
  have w := (selection A B φ ψ h k).2.2.2.1
  rw [Eigen,Complex.ofReal_zero,zero_smul] at w
  apply Complex.ofReal_injective
  rw [← implements,← implements,map_sub,map_smul,w,smul_zero,sub_zero,dot_sub_l,
    dot_scale_l,symmetric A B φ ψ (prepare A B φ ψ) u,w]
  simp [dot]

theorem stability (q : Profile) :
    q.level * (weight u - Complex.normSq (dot (prepare A B φ ψ) u)) ≤
      energy A B φ ψ u := by
  obtain ⟨c,hc⟩ := shift_exists A B φ ψ u h k
  have g := stable_if A B φ ψ _ q h k hc
  rw [shift_energy A B φ ψ u h k] at g
  exact (mul_le_mul_of_nonneg_left
    (best_subtraction _ u c (ground A B φ ψ h k).1) q.positive.le).trans g

theorem fidelity :
    (133801737490/10^12) * (weight u - Complex.normSq (dot (prepare A B φ ψ) u)) ≤
      energy A B φ ψ u := by
  obtain ⟨q⟩ := profile_exists
  refine le_trans (mul_le_mul_of_nonneg_right q.low ?_) (stability A B φ ψ u h k q)
  rw [← removed_mass _ _ (ground A B φ ψ h k).1]
  exact weight_nn _

end ClockNetwork.Offset
