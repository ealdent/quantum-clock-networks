import Formal.ClockCapacityOptimal

/-!
Split a nonzero test vector into a yes input and a no input.
Their squared norms supply the probabilities. A zero part never occurs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

open Witness Selection
structure Reader (H : Operator X) (Y : Type) [Fintype Y] where
  r : Reference Y
  T : Operator (X × Y)
  effect : Effect T
  conserve : Commute (joined H r.law) T

namespace Reader
variable (D : Reader H Y) (u : X → ℂ)
def yes (u : X → ℂ) := mean D.T (product u D.r.state)
theorem range : 0 ≤ D.yes u ∧ D.yes u ≤ weight u := by
  refine ⟨D.effect.lower _,?_⟩
  exact (D.effect.upper _).trans_eq (by rw [mass_product,D.r.normalized,mul_one])

def mistakes (P : Operator X) (u : X → ℂ) :=
  weight (P u) - D.yes (P u) + D.yes (u-P u)
def loss (P : Operator X) (u : X → ℂ) := D.mistakes P u / weight u

theorem valid (b : Sharp P) : D.mistakes P u ∈ Set.Icc 0 (weight u) := by
  obtain ⟨a,c⟩ := D.range (P u)
  obtain ⟨d,e⟩ := D.range (u-P u)
  rw [mistakes]
  constructor <;> linarith only [a,c,d,e,b.split u]

theorem cost (b : Sharp P) : D.loss P u ∈ Set.Icc 0 1 := by
  have e := D.valid u b
  exact ⟨div_nonneg e.1 (weight_nn _),div_le_one_of_le₀ e.2 (weight_nn _)⟩

theorem mistake_bound :
    weight (defect P D.r D.T u) ≤ D.mistakes P u := by
  refine (leftover D.effect _ _).trans_eq ?_
  rw [mass_product,D.r.normalized,mul_one,
    show product u D.r.state - product (P u) D.r.state = product (u-P u) D.r.state
      from (map_sub (Universal.tensor X D.r.state) _ _).symm]
  rfl

theorem universal (b : Sharp P) (p : u ≠ 0) {ε : ℝ} (h : accurate P D.r D.T ε) :
    D.loss P u ≤ ε := by
  have l := (abs_le.mp (h (P u))).1
  have t := (abs_le.mp (h (u-P u))).2
  rw [b.probability,b.twice] at l
  rw [b.complement,sub_zero] at t
  apply (div_le_iff₀ (lt_of_le_of_ne (weight_nn u) (Ne.symm (mt (weight_zero _).mp p)))).2
  unfold mistakes yes
  linarith only [l,t,congrArg (fun x => ε*x) (b.split u)]
end Reader

end ClockNetwork.Challenge
