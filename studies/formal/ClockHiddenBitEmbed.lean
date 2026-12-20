import Formal.ClockHiddenBitTwins

/-!
Embed flag coordinates using the transported physical modes. On a vector supported on the legal words the lamp keeps only its last coordinate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Spectrum Storage
variable (A B : Family (ZMod d) X) (α β : Source d) (w : Device d X → ℂ)

def embed : Offset.Map Flags (Space d X) where
  toFun := Spectrum.mode A B α β w
  map_add' f g := by simp [Spectrum.mode,add_smul,sum_add_distrib]
  map_smul' c f := by simp [Spectrum.mode,smul_sum,mul_smul]

theorem at_last : embed A B α β w lastWord = sheet A B α β w stored := by
  simp [embed,Spectrum.mode,lastWord,Meter.ket,ite_smul]

theorem at_lamp (f : Flags → ℂ) (h : ∀ l : Flags, l.2.2 = true → l ≠ stored → f l = 0) :
    lamp d X (embed A B α β w f) = f stored • embed A B α β w lastWord := by
  rw [at_last]
  change lamp d X (Spectrum.mode A B α β w f) = _
  funext ⟨p,l,z⟩
  rw [lamp_at,Spectrum.mode,sum_apply,sum_eq_single l]
  · simp only [Pi.smul_apply,smul_eq_mul,entry,if_true]
    by_cases m : l=stored
    · subst l
      simp [stored]
    rw [if_neg m,mul_zero]
    split
    next b => rw [h l b m,zero_mul]
    rfl
  · intro l' _ e
    simp [entry,Ne.symm e]
  simp

theorem last_lit : lamp d X (embed A B α β w lastWord) = embed A B α β w lastWord := by
  rw [at_lamp]
  · simp [lastWord,Meter.ket]
  intro l _ m
  simp [lastWord,Meter.ket,Ne.symm m]

theorem column_lit (t : ℝ) :
    lamp d X (embed A B α β w (column t)) = (minor t:ℂ) • embed A B α β w lastWord := by
  rw [at_lamp]
  · simp [column,stored,legalVector]
  rintro ⟨_|_,_|_,_|_⟩ <;> simp [column,stored,legalVector]

end ClockNetwork.HiddenBit
