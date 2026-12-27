import Formal.ClockBinaryStatesSupport

/-!
A reader acts on the system and an independent reference.
Compressing its joint effect against that reference yields one
system matrix. The Born probabilities depend only on the density
matrix and do not provide the reader with a ticket index.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryStates
open Readout Resonance Register Offset Apparatus Grouped

open Challenge Storage
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}
variable (L : Fin n → Link H P)

def induced (D : Reader H Y) : Operator X :=
  pullback (Universal.tensor X D.r.state) D.T

def probability (E : Operator X) (ρ : Mat X) :=
  (LinearMap.toMatrix' E * ρ).trace.re

theorem prob_ray (E : Operator X) (u : X → ℂ) : probability E (ray u) = mean E u := by
  rw [probability,ray_prob,mean]

theorem valid (D : Reader H Y) : Effect (induced D) := by
  refine pulled_effect _ _ (fun u => ?_) D.effect
  change weight (product u D.r.state) = weight u
  rw [mass_product,D.r.normalized,mul_one]

theorem recover (D : Reader H Y) (u : X → ℂ) : mean (induced D) u = D.yes u := by
  rw [mean,induced,pull_form]
  rfl

theorem integrate (E : Operator X) (b : Bool) :
    probability E (pooled L b) = ∑ t, given L b t * mean E (vector L t) := by
  simp only [probability,pooled,Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,
    Matrix.trace_smul,ray_prob,Complex.real_smul,Complex.re_sum,
    Complex.re_ofReal_mul,mean]

theorem accepted (D : Reader H Y) (b : Bool) :
    probability (induced D) (pooled L b) = ∑ t, given L b t * D.yes (vector L t) := by
  simp only [integrate,recover]

end ClockNetwork.BinaryStates
