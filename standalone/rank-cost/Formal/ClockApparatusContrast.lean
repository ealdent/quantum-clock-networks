import Formal.ClockApparatusImprint
import Formal.ClockApparatusInvariant

/-!
A battery of energy spread σ gives every outcome at most
σ times a known coefficient of departure from the common
idle probability, independently of the number of labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Flag Offset

theorem label_unit (i : ZMod d) : weight (label i) = 1 := by
  apply Complex.ofReal_injective
  rw [← dot_self,Flag.pick]
  simp [label,packet,Meter.ket]

variable (A B : Family (ZMod d) X) (i : ZMod d) (η : ℝ)
variable {m : ℕ} [NeZero m] (Q : Meter m (Window d)) (j : ZMod m)
theorem contrast :
    imbalance A B (effect Q j) (terminal A B i (1+η) (idle d))
      (terminal A B i 0 (label i)) =
      -5*(distribution Q η i j - expect Q j (idle d)) := by
  rw [read_imbalance _ _ _ _ _ (Flag.hermitian Q j),distribution]
  have e := tag_form i η _ (Flag.hermitian Q j)
  simp only [mean,Flag.form,Flag.expect] at e ⊢
  linarith only [e]

def spreadFactor := Real.sqrt (1+2*(1+η)^2)
def radius (a : ℝ) (r : Reference Y) :=
  spreadFactor η * Real.sqrt r.variance / (5*|a|)

variable (r : Reference Y) (a : ℝ) (φ ψ : Source d)
variable {G : Operator X} {δ : ℝ} (P : Pair G δ) (s : SymmetricOp G)
variable (t : permitted r a φ ψ P Q) (g : a ≠ 0)

include s t g
theorem small :
    |distribution Q η i j - expect Q j (idle d)| ≤ radius η a r := by
  have w := shared_bound φ ψ a P s _ (Flag.hermitian Q j)
    (terminal (left P d) (right P d) i (1+η) (idle d)) (terminal (left P d) (right P d) i 0 (label i)) r (t j)
  rw [contrast,terminal_mass,terminal_mass,idle_unit,label_unit] at w
  rw [radius,le_div_iff₀ (by have := abs_pos.mpr g;positivity)]
  apply le_of_sq_le_sq _ (by unfold spreadFactor;positivity)
  rw [mul_pow,sq_abs,mul_pow,sq_abs,mul_pow,Real.sq_sqrt r.nonnegative,spreadFactor,
    Real.sq_sqrt (by positivity)]
  linarith only [w]

end ClockNetwork.Apparatus
