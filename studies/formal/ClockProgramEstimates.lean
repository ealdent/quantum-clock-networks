import Formal.ClockProgramMarkov

/-!
A conditional theorem. Uniform squared error for an ideal estimator
and an event bound for a single common decoder are the two inputs.
They are not properties assumed of arbitrary state ensembles.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ProgramPacking
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates
open scoped ComplexOrder MatrixOrder
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
variable {ν n m : ℕ} {δ : ℝ} {C η K : ℝ}

def Box (x : Fin ν → ℝ) := ∀ k, x k ∈ Set.Icc (0:ℝ) 1

structure Estimates (X J : Type) [Fintype X] [Fintype J] (ν m : ℕ) (C η : ℝ) where
  σ : (Fin ν → ℝ) → Mat X
  state : ∀ x, Box x → State (σ x)
  F : Test X J
  guess : J → Fin ν → ℝ
  p : (Fin ν → ℝ) → J → ℝ
  positive : ∀ x, Box x → ∀ j, 0 ≤ p x j
  total : ∀ x, Box x → ∑ j, p x j = 1
  mse : ∀ x, Box x → ∑ j, p x j * loss x (guess j) ≤ C / (m:ℝ)^2
  simulate : ∀ x, Box x → ∀ hit, mass hit (p x) - mass hit (F.prob (σ x)) ≤
    4 * Real.sqrt 2 * m * Real.sqrt η

namespace Estimates
variable (A : Estimates X J ν m C η)

include A
theorem success (hm : 0 < m) (k : 0 < K) (b : 16*C ≤ K^2)
    (u : 4 * Real.sqrt 2 * m * Real.sqrt η ≤ 1/4)
    {x : Fin ν → ℝ} (e : Box x) :
    1/2 ≤ mass (fun j => near (K/m) x (A.guess j)) (A.F.prob (A.σ x)) := by
  have r := markov (div_pos k (Nat.cast_pos.mpr hm)) x A.guess (A.p x) (A.positive x e)
    (A.total x e) ((A.mse x e).trans (spacing m hm b))
  have t := (A.simulate x e (fun j => near (K/m) x (A.guess j))).trans u
  linarith

theorem finite (hm : 0 < m) (k : 0 < K) (b : 16*C ≤ K^2)
    (u : 4 * Real.sqrt 2 * m * Real.sqrt η ≤ 1/4)
    (l : K/m * n ≤ 1) :
    ((n:ℝ)+1)^ν * (1/2) ≤ (Fintype.card X:ℝ) := by
  have g := div_pos k (Nat.cast_pos.mpr hm)
  have j (i : Grid ν n) : Box (point (K/m) i) := inside g l i
  have t := A.F.count (fun i => A.σ (point (K/m) i)) (fun i => A.state _ (j i))
    (fun i a => near (K/m) (point (K/m) i) (A.guess a))
    (fun _ _ _ p q => separate _ g p q) (fun i => A.success hm k b u (j i))
  simpa [Grid,Fintype.card_fun] using t
end Estimates

end ClockNetwork.ProgramPacking
