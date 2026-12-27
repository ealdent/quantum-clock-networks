import Formal.ClockBentMaximumLottery

/-!
Reflect the label ordering. The complex Fourier entries become their conjugates, so the pair weights are unchanged.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BentMaximum
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site node atom band localClock)
open ToneRead (spin)
open ExchangeRead (angle shifted contrast)
open ExchangeLimit (Grid Separated)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] {d r m n : ℕ} {s t : ℝ}
variable {i j : Fin d} {x y : Site d} {F H : Site d → ℝ}
open QuadraticLadder (Freq)
variable {D : ℕ}
open BandMaximum (Cross rate guarantee)
open QuadraticLadder (left bow)
variable {L : ℕ}


theorem reflected (i : Fin d) :
    node i.rev = BandClock.root d ^ (d-1) * conj (node i) := by
  have g : node i.rev * node i = BandClock.root d ^ (d-1) := by
    rw [node,node,← pow_add,Fin.val_rev,show d-(i.val+1)+i.val = d-1 by omega]
  have z := BandClock.cancel i 1
  rw [pow_one] at z
  rw [← g,mul_assoc,z,mul_one]

theorem opposite (i j : Fin d) :
    BandMaximum.ratio i.rev j.rev = conj (BandMaximum.ratio i j) := by
  have e := BandClock.root_cancel d (d-1)
  simp only [BandMaximum.ratio,reflected,map_mul,starRingEnd_self_apply]
  linear_combination conj (node i)*node j*e

def weightAt (r : ℕ) (i j : Fin d) := ‖band d r (i,i) (j,j)‖^2

theorem reverse (r : ℕ) (i j : Fin d) : weightAt r i.rev j.rev = weightAt r i j := by
  have h : band d r (i.rev,i.rev) (j.rev,j.rev) = conj (band d r (i,i) (j,j)) := by
    simp only [BandMaximum.entry,opposite,map_mul,map_sum,map_pow,Complex.conj_ofReal]
  rw [weightAt,weightAt,h,Complex.norm_conj]

def contribution (r : ℕ) (F : Site d → ℝ) (s : ℝ) (i j : Fin d) :=
  |sin (angle F s (i,i) (j,j))| * weightAt r i j

theorem reduced (r : ℕ) (F : Site d → ℝ) (s : ℝ) :
    contrast F (band d r) s = ∑ i, ∑ j, contribution r F s i j := by
  rw [ExchangeRead.contrast,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · rfl
    intro k _ v
    have z : band d r (i,i) (j,k) = 0 :=
      Classical.byContradiction fun a => v (BandClock.present a).2.symm
    simp [ExchangeRead.signal,z]
  intro k _ v
  apply sum_eq_zero
  intro j _
  have z : band d r (i,k) j = 0 :=
    Classical.byContradiction fun a => v (BandClock.present a).1.symm
  simp [ExchangeRead.signal,z]

end ClockNetwork.BentMaximum
