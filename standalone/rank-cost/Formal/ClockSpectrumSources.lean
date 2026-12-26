import Formal.ClockSpectrumSheet

/-!
Each private wire contributes either zero or its projection eigenvalue.
The readiness check includes the forbidden words.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection Universal
variable (A B : Family (ZMod d) X) (α β : Source d) (w : Device d X → ℂ)
variable (i : Bool) (l m : Flags) (y : ZMod d) (k : Device d X)

def charge (i : Bool) (l : Flags) (a : ℝ) := if Offset.ready i l then a else 0

theorem input_line (h : Offset.ready i m) :
    ∃ a : ℂ, port (sheet A B α β w l) i m y k = a • (if i then α else β) := by
  by_cases g : m = l
  · subst m
    refine ⟨(if i then β else α) y * track A B (arrange i 0 y) l w k,?_⟩
    funext x
    rw [port,entry,if_pos rfl,idle A B l i x y h]
    cases i <;> simp [inputs,pairWave,arrange] <;> ring
  exact ⟨0,funext fun x => by simp [port,entry,g]⟩

theorem private_action (φ : Source d) (h : weight φ=1) (a : ℝ)
    (g : Rate φ (if i then α else β) a) :
    sourceTerm i φ (sheet A B α β w l) = (charge i l a:ℂ) • sheet A B α β w l := by
  funext z
  obtain ⟨⟨m,y,k,x⟩,rfl⟩ := (wires i).surjective z
  simp only [wire_action φ h,Equiv.symm_apply_apply]
  change (if Offset.ready i m then Offset.pin φ (port (sheet A B α β w l) i m y k) x else 0) =
    (charge i l a:ℂ) * port (sheet A B α β w l) i m y k x
  by_cases e : m=l
  · subst m
    by_cases b : Offset.ready i l
    · obtain ⟨t,u⟩ := input_line A B α β w i l l y k b
      have f : Offset.pin φ (if i then α else β) = (a:ℂ) • (if i then α else β) := g
      rw [if_pos b,u,map_smul,f,smul_comm,charge,if_pos b]
      rfl
    simp [charge,b]
  have f : port (sheet A B α β w l) i m y k = 0 := funext fun _ => by simp [port,entry,e]
  simp [f]

end ClockNetwork.Spectrum
