import Formal.ClockTrialsDecision

/-!
Start with a common support of signed frequencies. Each
nonzero coefficient retains both its channel and its
frequency. Zero coefficients, including cancellations,
are excluded from the classification.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ClockTrials
open Readout Resonance Register Offset Apparatus Grouped

variable {J Y A : Type} {ε : ℝ}
open SpectralDirection
variable [Fintype J] {Λ : Finset ℝ} {p : Table J} {d : J → ℝ → ℂ} {N : ℕ}

abbrev Active (Λ : Finset ℝ) (d : J → ℝ → ℂ) :=
  {i : J × Λ // d i.1 i.2 ≠ 0}

def channel (i : Active Λ d) := i.val.1
def frequency (i : Active Λ d) : ℝ := i.val.2
def coefficient (i : Active Λ d) := d (channel i) (frequency i)

def Detects (Λ : Finset ℝ) (d : J → ℝ → ℂ) :=
  Witness (frequency (Λ := Λ) (d := d)) coefficient

theorem determined (j : J) :
    Set.InjOn (frequency (Λ := Λ) (d := d)) (group (channel (Λ := Λ) (d := d)) j) := by
  intro x g y h e
  exact Subtype.ext (Prod.ext ((mem_filter.mp g).2.trans (mem_filter.mp h).2.symm)
    (Subtype.ext e))

theorem length (Λ : Finset ℝ) (d : J → ℝ → ℂ) :
    Enough (channel (Λ := Λ) (d := d)) Λ.card := fun j =>
  card_le_card_of_injOn frequency (fun i _ => i.val.2.property) (determined j)

theorem expansion (e : ∀ j t, (p j t:ℂ) = Onset.signal Λ id (d j) t) :
    Expansion (channel (Λ := Λ) (d := d)) frequency coefficient p := by
  refine ⟨fun i => i.property,determined,fun j t => ?_⟩
  rw [e,Onset.signal,Onset.signal]
  symm
  apply sum_bij_ne_zero (fun i _ _ => frequency i)
  · exact fun i _ _ => i.val.2.property
  · exact fun _ b _ _ g _ h => determined j b g h
  · intro x b g
    have n : d j x ≠ 0 := left_ne_zero_of_mul g
    let i : Active Λ d := ⟨(j,⟨x,b⟩),n⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,g,rfl⟩
  intro i b _
  rw [coefficient,(mem_filter.mp b).2]
  rfl

end ClockNetwork.ClockTrials
