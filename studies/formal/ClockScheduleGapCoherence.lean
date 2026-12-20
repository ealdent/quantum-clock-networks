import Formal.ClockScheduleGapWeight

/-!
Relate the pairwise overlaps of arbitrary calibrated dates to the squared off-diagonal entries of their summed state at the diagonal threshold.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ScheduleGap
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site band)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J] {m d r n : ℕ}
variable {z : I → J → ℂ} {i j : J} {x y : I}
variable {A : Fin m → Fin d → ℂ} {k l : Fin d}
variable {a b c f : ℂ} {B : ℝ}
variable {G : Fin d → ℝ} {u v w y' : Fin d} {τ : Fin m → ℝ} {N D : ℕ}
open QuadraticLadder (left)
variable {L : ℕ}
open TickLimit (Readings sumState)
open QuadraticLadder (diagonalMass)
variable {Z : Type} [Fintype Z] {ρ : Mat Z} {U : I → Mat Z}


def off (U : I → Mat Z) (i j : Z) :=
  if i = j then 0 else ‖sumState U i j‖^2

omit [Fintype Z] in
theorem pos (U : I → Mat Z) (i j : Z) : 0 ≤ off U i j :=
  ite_nonneg le_rfl (sq_nonneg _)

theorem cross (h : Readings ρ U) (q : purity ρ = (Fintype.card I:ℝ)*diagonalMass ρ) :
    TickLimit.cross U = ∑ i, ∑ j, off U i j := by
  have u : purity (sumState U) = diagonalMass (sumState U) + ∑ i, ∑ j, off U i j := by
    rw [TickLimit.split (TickLimit.sum_hermitian h),ExchangeLimit.expand,
      Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases v : i = j <;> simp [off,v,ExchangeLimit.mass]
  rw [TickLimit.same h,TickLimit.inner h,q,sq,mul_assoc] at u
  exact add_left_cancel u

theorem subset (U : I → Mat (Site d)) :
    (∑ i, ∑ j, off U (i,i) (j,j)) ≤ ∑ x, ∑ y, off U x y := by
  rw [Fintype.sum_prod_type (fun x => ∑ y, off U x y)]
  refine sum_le_sum fun i _ => le_trans ?_
    (single_le_sum (f:=fun k => ∑ y, off U (i,k) y)
      (fun _ _ => sum_nonneg fun _ _ => pos _ _ _) (mem_univ i))
  dsimp only
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun j _ => single_le_sum (f:=fun k => off U (i,i) (j,k))
    (fun _ _ => pos _ _ _) (mem_univ j)

end ClockNetwork.ScheduleGap
