import Formal.ClockPhaseAccuracyAngle

/-!
A single qubit and the same sharp effect realize every
allowed pair of probabilities. Multiplying the two
coordinates by opposite phases changes the equatorial
angle by twice either phase, up to a global factor.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseAccuracy
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {u : Z → ℂ} {e : Z → ℂ} {α β γ x y : ℝ}
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


def move (a b : ℝ) (j : Bool) := if j then b-a else a-b

def point (a : ℝ) := ray (ToneRead.bit (2*a))

theorem direction (a b : ℝ) (j : Bool) :
    twist (move a b) j * ToneRead.bit (2*a) j =
      spin (a-b) * ToneRead.bit (2*b) j := by
  simp only [twist,move,ToneRead.bit,← mul_div_assoc,← ToneRead.add]
  cases j <;> simp only [if_true,Bool.false_eq_true,if_false]
  congr 2;ring

theorem turn (a b : ℝ) : rotate (twist (move a b)) (point a) = point b := by
  ext i j : 1
  have z : spin (a-b) * conj (spin (a-b)) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ToneRead.unit,one_pow,Complex.ofReal_one]
  simp only [rotate,point,ray,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def]
  rw [← mul_assoc,direction,mul_assoc,← map_mul,mul_comm (ToneRead.bit (2*a) j),direction,
    map_mul]
  linear_combination (ToneRead.bit (2*b) i * conj (ToneRead.bit (2*b) j)) * z

theorem exact_range (k : δ ∈ Set.Icc 0 (π/2)) :
    Close δ x y ↔
      ∃ (ρ : Mat Bool) (F : Bool → ℝ), State ρ ∧ (∀ i, |F i| ≤ δ) ∧
        probability ToneRead.yes ρ = x ∧ probability ToneRead.yes (rotate (twist F) ρ) = y := by
  constructor
  · intro c
    have b := (angular c.left c.right k).mp c
    refine ⟨point (tilt x),move (tilt x) (tilt y),Abstain.state (ToneRead.normalized _),?_,
      read c.left,?_⟩
    · intro i
      cases i <;> simp only [move,if_true,Bool.false_eq_true,if_false]
      · exact b
      rwa [abs_sub_comm]
    rw [turn]
    exact read c.right
  rintro ⟨ρ,F,h,p,rfl,rfl⟩
  exact controls (Storage.yes_effect ToneRead.sharp) h k p

end ClockNetwork.PhaseAccuracy
