import Formal.ClockSpectrumSplit

/-!
Every physical eigenvalue survives on a nonzero eight-word block.
No assumption about overlap with the prepared state is needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Universal
variable (A B : Family (ZMod d) X) (φ ψ : Source d)
variable (h : weight φ=1) (k : weight ψ=1)
include h k
theorem complete (v : Space d X → ℂ) (u : v ≠ 0)
    (e : ℝ) (t : Eigen (Offset.law A B φ ψ) e v) :
    ∃ (a b r : Bool) (f : Flags → ℂ), f ≠ 0 ∧ Solves (bit a) (bit b) (bit r) e f := by
  obtain ⟨⟨⟨x,y⟩,l,z⟩,j⟩ : ∃ i, v i ≠ 0 := by
    by_contra! g
    exact u (funext g)
  obtain ⟨w,q⟩ := onto A B (x,y) l (Meter.ket z)
  let F (α β : Source d) (r : Device d X → ℂ) := dot (sheet A B α β r l) v
  have m : F (Meter.ket x) (Meter.ket y) w ≠ 0 := by
    unfold F
    rw [probe,pick,q]
    simpa [dot,Meter.ket,row] using j
  obtain ⟨a,α,g,c⟩ := select_rate φ h (fun i => F i (Meter.ket y) w)
    (fun _ _ => by simp only [F,plus_left,dot_plus]) _ m
  obtain ⟨b,β,s,d'⟩ := select_rate ψ k (fun i => F α i w)
    (fun _ _ => by simp only [F,plus_right,dot_plus]) _ c
  obtain ⟨r,W,p,n⟩ := select_rate (initialState A B) (signal_unit ..) (F α β)
    (fun _ _ => by simp only [F,plus_last,dot_plus]) _ d'
  exact ⟨a,b,r,_,fun y => n (congrFun y l),equations A B φ ψ h k g s p v e t⟩

end ClockNetwork.Spectrum
