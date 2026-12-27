import Formal.ClockSelectorGround

/-!
A cell is an A ring paired with the corresponding B ring.
Use exactly one excitation in either position. Unpairing the
tensor coordinates identifies the selected state with the
original synchronized register, down to the amplitudes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {X : Type} [Fintype X] {m : ℕ}

variable {G : Operator X} {δ : ℝ} (P : Pair G δ)

def cell : Family Bool (X × X) where
  vec b := pairWave (letter P (!b)) (letter P b)
  orth i j := by
    rw [pair_dot,letter_dot,letter_dot]
    cases i <;> cases j <;> simp

theorem cell_energy (b : Bool) :
    Eigen (independentOp G) (2+δ) ((cell P).vec b) := by
  cases b
  · rw [show 2+δ = 1+δ+1 by ring]
    exact pair_energy G _ _ _ _ P.excited P.base
  rw [show 2+δ = 1+(1+δ) by ring]
  exact pair_energy G _ _ _ _ P.base P.excited

abbrev Paired (m : ℕ) (X : Type) := ArraySpace m (X × X)
abbrev Sides (m : ℕ) (X : Type) := Bank (m+1) X × Bank (m+1) X

def unpair (m : ℕ) (X : Type) : Paired m X ≃ Sides m X :=
  Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => X) (fun _ => X)

def wire (m : ℕ) (X : Type) : (Sides m X → ℂ) ≃ₗ[ℂ] (Paired m X → ℂ) where
  toFun v := v ∘ unpair m X
  invFun u := u ∘ (unpair m X).symm
  left_inv _ := by funext z; simp
  right_inv _ := by funext z; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pair_string (k : Cut m) (x : Paired m X) :
    string (cell P) (before k) x =
      (togetherFamily (left P (m+1)) (right P (m+1))).vec (ZMod.finEquiv (m+1) k)
        (unpair m X x) := by
  change (∏ i, letter P (!(before k i)) (x i).1 * letter P (before k i) (x i).2) = _
  rw [prod_mul_distrib]
  rfl

theorem same_clock (m : ℕ) :
    ideal (cell P) m = wire m X (prepared P (m+1)) := by
  funext x
  refine Fintype.sum_equiv (ZMod.finEquiv (m+1)).toEquiv _ _ fun k => ?_
  exact congrArg (amp (m+1) * ·) (pair_string P k x)

end ClockNetwork.Selection
