import Formal.ClockTrialsLines

/-!
One fixed grid realizes every learnable exact question
about orientation and origin. A separate decoder can be
chosen for each question.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ClockTrials
open Readout Resonance Register Offset Apparatus Grouped

variable {J Y A : Type} {ε : ℝ}
open SpectralDirection
variable [Fintype J] {Λ : Finset ℝ} {p : Table J} {d : J → ℝ → ℂ} {N : ℕ}

def Allowed (O : Prop) (P : ℝ × Bool → Y) :=
  ∃ g : Bool → Y, (∀ x : ℝ × Bool, P x = g x.2) ∧ (O ∨ g true = g false)

def Complete (p : Table J) (N : ℕ) (h : ℝ) (O : Prop) :=
  (Better (oriented p) Prod.snd ↔ O) ∧
    (Reliable (oriented p) Prod.snd (questions J N h) ↔ O) ∧
    ∀ (Y : Type) (P : ℝ × Bool → Y),
      (Better (oriented p) P ↔ Allowed O P) ∧
      (Reliable (oriented p) P (questions J N h) ↔ Allowed O P)

theorem short (v : Valid p) (e : ∀ j s, (p j s:ℂ) = Onset.signal Λ id (d j) s)
    (l : Λ.card ≤ N) {W : ℝ} (b : 0 < W) :
    ∃ h : ℝ, 0 < h ∧ (∀ i : Fin N, i.val*h ∈ Set.Ico 0 W) ∧
      Complete p N h (Detects Λ d) := by
  have r := expansion e
  have w : Enough (channel (Λ := Λ) (d := d)) N := fun j => (length Λ d j).trans l
  obtain ⟨h,t,q,g⟩ := steps r N b
  refine ⟨h,t,g,direction r v,?_,fun _ P => classify r v w q P⟩
  have u := classify r v w q Prod.snd
  exact u.2.trans (u.1.symm.trans (direction r v))

end ClockNetwork.ClockTrials
