import Formal.ClockWitnessRefinement

/-!
Apply both full detectors before consulting the memory.
Keep a memory vector for every pair of sharp or fallback
branches. Parseval holds on the full product space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (A B : Family (ZMod d) X) (u : (X × X) × Y → ℂ)

def branch (i j : Slot d X) (y : Y) :=
  decoded B (fun b => decoded A (fun a => u ((a,b),y)) i) j

omit [Fintype Y] in
theorem sharp_branches (i j : ZMod d) :
    branch A B u (.inl i) (.inl j) = extract (grid A B) u (i,j) := by
  funext y
  change dot (B.vec j) (fun b => dot (A.vec i) (fun a => u ((a,b),y))) =
    dot (pairWave (A.vec i) (B.vec j)) (slice u y)
  simp only [dot,Fintype.sum_prod_type,mul_sum,pairWave,map_mul,slice]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem branch_total : ∑ i, ∑ j, weight (branch A B u i j) = weight u := by
  simp only [weight,branch]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  simp only [decoded_mass]
  rw [sum_comm]
  have h (y : Y) :
      ∑ i, weight (fun b => decoded A (fun a => u ((a,b),y)) i) = weight (slice u y) := by
    rw [weight,Fintype.sum_prod_type]
    conv_lhs => arg 2; ext i; rw [weight]
    rw [sum_comm,sum_comm (f:=fun i j => Complex.normSq (slice u y (i,j)))]
    exact sum_congr rfl fun b _ => decoded_mass A _
  simp only [h,slices]
  rfl

theorem branch_grid :
    ∑ i, ∑ j, weight (branch (direct A) (inverse B) u (.inl i) (.inl j)) =
      population A B u := by
  have p : population A B u = population (direct A) (inverse B) u :=
    sum_congr rfl fun _ _ => (same_span ..).symm
  rw [p]
  simp only [sharp_branches,population,selected,weight,Fintype.sum_prod_type]
  rw [sum_comm (f:=fun y i => ∑ j, Complex.normSq ((grid (direct A) (inverse B)).coefficients (slice u y) (i,j)))]
  exact sum_congr rfl fun _ _ => sum_comm

end ClockNetwork.Witness
