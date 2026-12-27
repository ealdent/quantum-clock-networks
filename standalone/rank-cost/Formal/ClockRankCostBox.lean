import Formal.ClockRankCostIntegral

/-!
The coordinates of a total reference energy are sums of
integer multiples of the ladder positions. Count a containing
box without assuming that all combinations occur.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RankCost
open Readout Resonance Register Offset Apparatus Grouped

open Reservoir
variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ}
variable (a : I → J → ℤ)

def width := ∑ j, ∑ i, (a i j).natAbs

def digit (x : Rack I n) (j : J) := ∑ i, a i j * (x i).val

abbrev Side (w n : ℕ) := Set.Icc (-(↑(w*n):ℤ)) (↑(w*n):ℤ)

theorem side (w n : ℕ) : Fintype.card (Side w n) = 2*(w*n)+1 := by
  unfold Side
  rw [Fintype.card_Icc,Int.card_Icc]
  omega

theorem small (x : Rack I n) (j : J) : digit a x j ∈ Side (width a) n := by
  apply abs_le.mp
  have z : (∑ i, (a i j).natAbs) ≤ width a :=
    single_le_sum (f:=fun k => ∑ i, (a i k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
  refine (abs_sum_le_sum_abs (fun i => a i j * (x i).val) univ).trans ?_
  apply le_trans _ (Int.ofNat_le.mpr (Nat.mul_le_mul_right n z))
  rw [sum_mul,Nat.cast_sum]
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),Int.natCast_mul,Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (x i).isLt.le) (abs_nonneg _)

theorem count [NeZero n] :
    Fintype.card (J → Side (width a) n) ≤ ((2*width a+1)*n)^Fintype.card J := by
  rw [Fintype.card_fun,side]
  apply Nat.pow_le_pow_left
  rw [add_mul,one_mul,mul_assoc]
  exact Nat.add_le_add_left (NeZero.pos n) _

end ClockNetwork.RankCost
