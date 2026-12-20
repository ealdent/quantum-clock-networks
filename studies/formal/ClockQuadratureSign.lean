import Formal.ClockQuadratureError

/-!
The oriented area never crosses zero when the reading
error is at most one quarter of a nonzero coherence.
Neither the phase nor its amplitude enters the score.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Quadrature
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness ClockTrials
open scoped ComplexConjugate
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {A : X → ℝ} {B : Y → ℝ} {ρ : Mat (X × Y)}
variable {i j : X × Y} {s t g a b ε : ℝ} {z : ℂ} {f : Bool}
open Real
variable {w : Fin 5 → ℝ} {x y : ℝ}

theorem positive_margin (l : 13*ε^2 < x^2+y^2)
    (p : ∀ k, |w k - record b x y f k| ≤ ε) :
    decideSign w = f := by
  obtain ⟨a,c,d,e⟩ := errors p
  cases f
  · change |center w 3 + 2*(-y)| ≤ _ at d
    change |center w 4 - 2*(-x)| ≤ _ at e
    have r : |-center w 4 - 2*x| ≤ 4*ε := by
      rw [show -center w 4 - 2*x = -(center w 4 - 2*(-x)) by ring,abs_neg]
      exact e
    rw [mul_neg,← sub_eq_add_neg] at d
    apply decide_eq_false
    unfold score
    nlinarith only [l,agree a r,agree c d]
  change |center w 3 + 2*y| ≤ _ at d
  change |center w 4 - 2*x| ≤ _ at e
  have r : |-center w 3 - 2*y| ≤ 4*ε := by
    rw [show -center w 3 - 2*y = -(center w 3 + 2*y) by ring,abs_neg]
    exact d
  apply decide_eq_true
  unfold score
  nlinarith only [l,agree a e,agree c r]

theorem correct (d : g ≠ 0) (m : z ≠ 0)
    (p : ∀ k, |w k - sample g b z t f k| ≤ ‖z‖/4) :
    decideSign w = f := by
  simp only [values d] at p
  refine positive_margin ?_ p
  rw [radius]
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr m)]

theorem stable (d : g ≠ 0) (b : ℝ) (m : z ≠ 0) :
    Stable (oriented (circle g b z)) Prod.snd (settings g) :=
  ⟨decideSign,‖z‖/4,div_pos (norm_pos_iff.mpr m) (by norm_num),fun _ _ a => correct d m a⟩

end ClockNetwork.Quadrature
