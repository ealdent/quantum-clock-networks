import Formal.ClockPhaseCodeSystem

/-!
Turn any verified real-system solution into the ordered clock
measurement, including the sign reversal of all nonzero times.
The integer instances are checked separately.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {a ε z : ℝ} {r : Fin 28 → ℝ}
open Onset Onset.Past FiniteDial
variable {p t : ℝ}
open Matrix
namespace Certificate

variable {r w : J → ℝ}

def reading (r : J → ℝ) : Option J → ℝ
  | none => 0
  | some i => -r i

def mass (p : ℝ) (w : J → ℝ) : Option J → ℝ
  | none => p
  | some i => w i

theorem erased (e : system r *ᵥ w = rhs p) (g : labels) :
    ∑ j, (mass p w j:ℂ) * rotation (gap 1 g) (reading r j) = 0 := by
  rw [Fintype.sum_option]
  simp only [mass,reading,(solve e).2]
  simp [rotation]

def rule (e : system r *ᵥ w = rhs p) (v : 0 < p) (d : ∀ i, 0 < w i) :
    Rule levels 1 (Option J) where
  time := reading r
  prob := mass p w
  positive i := by cases i; exact v; exact d _
  total := by
    rw [Fintype.sum_option]
    simp only [mass,(solve e).1]
    ring
  zero i j f := by
    obtain ⟨g,x|x⟩ := all_gaps 1 i j f
    · rw [← x]; exact erased e g
    have h := congrArg (conj : ℂ → ℂ) (erased e g)
    simpa only [map_sum,map_mul,Complex.conj_ofReal,flip_time,x,neg_neg,map_zero] using h

theorem realization (e : system r *ᵥ w = rhs p) (v : 0 < p) (d : ∀ i, 0 < w i)
    (u : Function.Injective r) (h : ∀ i, 1000 < r i) :
    ∃ R : Rule levels 1 (Option J), Fintype.card (Option J) = 746 ∧
      Function.Injective R.time ∧ R.time none = 0 ∧ R.prob none = p ∧
      ∀ i, R.time (some i) = -r i ∧ R.time (some i) < -1000 := by
  refine ⟨rule e v d,by rw [Fintype.card_option,size],?_,rfl,rfl,fun i => ⟨rfl,neg_lt_neg (h i)⟩⟩
  change Function.Injective (reading r)
  rintro (_|i) (_|j) g
  · rfl
  · simp only [reading] at g
    linarith [h j]
  · simp only [reading] at g
    linarith [h i]
  exact congrArg some (u (neg_injective g))

end Certificate

end ClockNetwork.PhaseCode
