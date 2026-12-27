import Formal.ClockScheduleGapSpread

/-!
There are exactly r labels per residue. Losing alignment within one residue forces positive total squared overlap across different residues.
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


def outside (A : Fin m → Fin d → ℂ) :=
  ∑ i : Fin d, ∑ j : Fin d, if i.val%m = j.val%m then 0 else ‖gram A i j‖^2

def inside (A : Fin m → Fin d → ℂ) :=
  ∑ i : Fin d, ∑ j : Fin d, if i.val%m = j.val%m then spread A i j else 0

theorem count (h : d = r*m) (i : Fin d) :
    (∑ j : Fin d, if i.val%m = j.val%m then (m:ℝ)^2 else 0) = r*(m:ℝ)^2 := by
  subst d
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  have e (j : Fin m) : i.val%m = j.val ↔ i.modNat = j := by rw [Fin.ext_iff];rfl
  simp [finProdFinEquiv_apply_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt
    (Fin.isLt _),e]

theorem balance (h : d = r*m) (A : Fin m → Fin d → ℂ) :
    inside A + cost A = (m:ℝ)*(d:ℝ)^2 + outside A := by
  have t : (m:ℝ)*(d:ℝ)^2 =
      ∑ i : Fin d, ∑ j : Fin d, if i.val%m = j.val%m then (m:ℝ)^2 else 0 := by
    simp only [count h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [h,Nat.cast_mul]
    ring
  rw [t,inside,cost,outside]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rw [spread,Fintype.card_fin,sub_add_cancel,add_zero]
  rfl

theorem compensation (h : d = r*m) (v : Units A) : inside A ≤ outside A := by
  have z := minimum v
  rw [Fintype.card_fin,Fintype.card_fin] at z
  linarith only [balance h A,z]

end ClockNetwork.ScheduleGap
