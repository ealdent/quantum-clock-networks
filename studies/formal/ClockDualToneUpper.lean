import Formal.ClockDualToneFinite

/-!
Independent repetitions of the four readings yield a
uniform guarantee for the sign. The bound is explicit
in the arithmetic mismatch and the number of repetitions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DualTone
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {x r β t v s ε : ℝ} {k : ℤ} {p q : ℕ}
open ClockTrials
variable {u : ℝ} {j f : Bool}
variable {δ : ℝ}
variable {n : ℕ}

def Reads (r β ε : ℝ) (n : ℕ) :=
  ∃ D : (Index → ℝ) → Bool, ∀ t f,
    1-ε ≤ run (ask r) D n (data r β t f) f

def failure (n : ℕ) (δ : ℝ) := 8*exp (-2*n*(sin δ/3)^2)

theorem upper (a : Minimum r β δ) (d : 0 < r) (m : 0 < δ) (k : 0 < n) :
    Reads r β (failure n δ) n := by
  obtain ⟨D,l⟩ := a.four d m
  have b : 0 < sin δ / 3 := by have := positive a.range m; positivity
  refine ⟨D,fun t f => ?_⟩
  have z := success (ask r) D (admissible r β t f) k b f (l t f)
    univ.toList 0 (by simp)
  apply le_trans _ z
  rw [length_toList,card_univ,show Fintype.card Index = 4 by decide]
  unfold failure
  push_cast
  exact le_of_eq (by ring)

theorem calls (D : (Index → ℝ) → Bool) (r : ℝ) (n : ℕ) :
    Tree (4*n) (run (ask r) D n) := by
  simpa only [show Fintype.card Index = 4 by decide] using budget (ask r) D n

theorem reliable (a : Minimum r β δ) (d : 0 < r) (m : 0 < δ) :
    Reliable (oriented (pair r β)) Prod.snd (ask r) := by
  obtain ⟨D,g⟩ := a.four d m
  have l := positive a.range m
  exact ClockTrials.stable (ClockTrials.valid (valid r β))
    ⟨D,sin δ/3,by positivity,fun x => g x.1 x.2⟩

theorem decision (a : Minimum r β δ) (d : 0 < r) :
    (Better (oriented (pair r β)) Prod.snd ↔ 0 < δ) ∧
    (Reliable (oriented (pair r β)) Prod.snd (ask r) ↔ 0 < δ) := by
  have b (w : Better (oriented (pair r β)) Prod.snd) : 0 < δ :=
    lt_of_le_of_ne a.range.1 (fun e => a.zero e.symm w)
  exact ⟨⟨b,fun g => (reliable a d g).better⟩,⟨fun w => b w.better,reliable a d⟩⟩

end ClockNetwork.DualTone
