import Formal.ClockInterveneEvidenceChord

/-! Distance between expected statistics on a common setting diagonal. The separation is uniform over grid sizes for any fixed visible transition. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Evidence
open scoped Classical
open Internal Filter
variable {A B L X : Type} {m n : ℕ}
variable {C D : Type}
variable (J : Laws A B C D)
variable {ρ : Table (A × B)} {τ : Table (C × D)}
variable {x y : Lab A B C D}

def strength (ρ : Table (A × B)) (τ : Table (C × D)) (x y : Lab A B C D) :=
  ‖ρ (order x).1 (order y).1‖ * ‖τ (order x).2 (order y).2‖

def center (ρ : Table (A × B)) (τ : Table (C × D)) (x y : Lab A B C D)
    (q : Question m) := readout J ρ τ (step m (gap J x y)) q x y

theorem visible (v : J.transition ρ τ x y) : 0 < strength ρ τ x y :=
  mul_pos (norm_pos_iff.mpr v.2.2.1) (norm_pos_iff.mpr v.2.2.2)

theorem distance {q w : Question m} (d : difference q = difference w) :
    ‖center J ρ τ x y q - center J ρ τ x y w‖ =
      ‖Pulse.wave (amount (step m (gap J x y)) q w * gap J x y)-1‖ * strength ρ τ x y := by
  simp only [center,readout,arrange,tensor,withProgram,strength]
  rw [multiplier _ _ _ d]
  rw [← sub_mul,← sub_one_mul,driven]
  simp only [norm_mul,unit_norm,one_mul,mul_assoc]
  rfl

theorem spacing (v : J.transition ρ τ x y) {q w : Question m}
    (d : difference q = difference w) (z : q ≠ w) :
    4 / (m:ℝ) * strength ρ τ x y ≤ ‖center J ρ τ x y q - center J ρ τ x y w‖ := by
  have a : gap J x y ≠ 0 := sub_ne_zero.mpr v.2.1
  rcases (first_ne d z).lt_or_gt with h|h
  · rw [norm_sub_rev,distance J d.symm]
    exact mul_le_mul_of_nonneg_right (ahead a h) (visible J v).le
  rw [distance J d]
  exact mul_le_mul_of_nonneg_right (ahead a h) (visible J v).le
end Evidence
end Decision

end ClockNetwork.Intervene.Visibility
