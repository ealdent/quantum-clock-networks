import Formal.ClockBentMaximumFlip

/-!
Pairing reflected chords removes the linear term in the loss for any reflection-invariant frequency error with bounded range.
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
variable {η : ℝ}


def EvenShift (F : Site d → ℝ) (η : ℝ) :=
  ∃ e : Fin d → ℝ, (∀ i, F (i,i) = (i.val:ℝ)+e i) ∧
    (∀ i, e i.rev = e i) ∧ ∀ i j, |e i-e j| ≤ η

theorem chord (a b c : ℝ) (h : b^2 ≤ c^2) :
    2*(1-c^2/2)*|sin a| ≤ |sin (a+b)| + |sin (-a+b)| := by
  have q : 1-c^2/2 ≤ |cos b| :=
    (sub_le_sub_left (div_le_div_of_nonneg_right h (by norm_num)) _).trans
      (one_sub_sq_div_two_le_cos.trans (le_abs_self _))
  calc
    _ ≤ 2 * |cos b| * |sin a| := by gcongr
    _ = |sin (a+b)-sin (-a+b)| := by
      rw [show sin (a+b)-sin (-a+b) = 2 * cos b * sin a by
        rw [sin_add,sin_add,sin_neg,cos_neg];ring,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := abs_sub _ _

theorem combined (r : ℕ) (u : EvenShift F η) (s : ℝ) (i j : Fin d) :
    2*(1-(η*s)^2/2)*contribution r (localClock d) s i j ≤
      contribution r F s i j + contribution r F s i.rev j.rev := by
  obtain ⟨e,p,q,v⟩ := u
  have a : angle F s (i,i) (j,j) =
      angle (localClock d) s (i,i) (j,j) + (e i-e j)*s := by
    rw [ExchangeRead.angle,p,p]
    change _ = ((i.val:ℝ)-j.val)*s + _
    ring
  have b : angle F s (i.rev,i.rev) (j.rev,j.rev) =
      -angle (localClock d) s (i,i) (j,j) + (e i-e j)*s := by
    rw [ExchangeRead.angle,p,p,q,q,Fin.val_rev,Fin.val_rev,
      Nat.cast_sub i.isLt,Nat.cast_sub j.isLt]
    change _ = -(((i.val:ℝ)-j.val)*s) + _
    push_cast
    ring
  rw [contribution,contribution,contribution,reverse,← add_mul,← mul_assoc,a,b]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply chord
  rw [mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact sq_le_sq' (abs_le.mp (v i j)).1 (abs_le.mp (v i j)).2

end ClockNetwork.BentMaximum
