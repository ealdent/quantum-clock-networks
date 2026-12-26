import Formal.ClockStorageBright

/-!
All the selected modes in a given block have the same direction
on the illuminated part. Their matrix elements cannot cancel.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Spectrum Selection
variable (A B : Family (ZMod d) X)
variable (α β : Source d) (w : Device d X → ℂ)
variable {f g : Flags → ℂ}
theorem visible_part (h : OnlyLast f) :
    lamp d X (mode A B α β w f) = f stored • sheet A B α β w stored := by
  funext ⟨p,l,z⟩
  rw [lamp_at,Spectrum.mode,sum_apply,sum_eq_single l]
  · simp only [Pi.smul_apply,smul_eq_mul,entry,if_true]
    by_cases m : l=stored
    · subst l
      simp [stored]
    rw [if_neg m,mul_zero]
    split
    next b => rw [h.2 l b m,zero_mul]
    rfl
  · intro l' _ e
    simp [entry,Ne.symm e]
  simp

theorem stored_sheet (x : α ≠ 0) (y : β ≠ 0) (v : w ≠ 0) :
    sheet A B α β w stored ≠ 0 := by
  have h : Meter.ket stored ≠ 0 := by
    intro t
    simpa [Meter.ket] using congrFun t stored
  simpa [Spectrum.mode,Meter.ket,ite_smul] using occupied A B x y v h

theorem visible (x : α ≠ 0) (y : β ≠ 0) (v : w ≠ 0) (s : OnlyLast f) (t : OnlyLast g) :
    dot (mode A B α β w f) (lamp d X (mode A B α β w g)) ≠ 0 := by
  have l : Sharp (lamp d X) := sharp
  have h : weight (sheet A B α β w stored) ≠ 0 :=
    mt (weight_zero _).mp (stored_sheet A B α β w x y v)
  rw [← l.twice,l.herm,visible_part A B α β w s,visible_part A B α β w t,
    dot_scale_r,dot_scale_l,dot_self]
  exact mul_ne_zero t.1 (mul_ne_zero (by simpa using s.1) (by exact_mod_cast h))

end ClockNetwork.Storage
