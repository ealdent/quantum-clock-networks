import Formal.ClockScheduleGapResidues

/-!
The total overlap across different residues bounds any one such overlap. It also bounds relative phase drift within a residue between any two dates.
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


theorem external (A : Fin m → Fin d → ℂ) (e : k.val%m ≠ l.val%m) :
    ‖gram A k l‖^2 ≤ outside A := by
  have w := one (v:=fun i j : Fin d =>
    if i.val%m = j.val%m then 0 else ‖gram A i j‖^2)
    (fun _ _ => ite_nonneg le_rfl (sq_nonneg _)) k l
  rw [if_neg e] at w
  exact w

theorem internal (h : d = r*m) (v : Units A) (e : k.val%m = l.val%m) :
    spread A k l ≤ outside A := by
  have w := one (v:=fun i j : Fin d =>
    if i.val%m = j.val%m then spread A i j else 0)
    (fun _ _ => ite_nonneg (nonnegative v _ _) le_rfl) k l
  rw [if_pos e] at w
  exact w.trans (compensation h v)

theorem drift (h : d = r*m) (v : Units A) (e : k.val%m = l.val%m) (x y : Fin m) :
    ‖relative A k l x - relative A k l y‖^2 ≤ 2*outside A :=
  (individual v k l x y).trans (by gcongr;exact internal h v e)

theorem diameter {B : ℝ} (v : Units A) (e : k.val%m ≠ l.val%m)
    (q : ∀ x y, ‖relative A k l x - relative A k l y‖^2 ≤ B) :
    (m:ℝ)^2 ≤ outside A + (m:ℝ)^2*B/2 := by
  have w := variance v k l
  have u := sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ) (fun y _ => q x y))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  rw [← w,spread,Fintype.card_fin] at u
  linarith only [u,external A e]

end ClockNetwork.ScheduleGap
