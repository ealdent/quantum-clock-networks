import Formal.ClockSeparableClockMix
import Formal.ClockProgramTrace

/-!
Complete constraints on the two complex contrasts at fixed
mean. Necessity does not use stationarity, purity of the
joint state or any assumption on the local density matrices.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}
variable {w : I → ℝ} {v : I → Joint → ℂ} {m : ℝ} {z : Bool → ℂ}

def Quantum (m : ℝ) (z : Bool → ℂ) : Prop :=
  (∀ j, ‖z j‖ ≤ m) ∧ m ≤ 1

def Region (m : ℝ) (z : Bool → ℂ) : Prop :=
  (∀ j, ‖z j‖ ≤ m) ∧ ‖z false‖ + ‖z true‖ ≤ 1/2 ∧ m + ‖z false‖ + ‖z true‖ ≤ 1

theorem universal (r : ℝ) (h : State ρ) :
    ∃ m z, Fits r ρ m z ∧ Quantum m z := by
  obtain ⟨v,e⟩ := ProgramPacking.rays h.positive
  have f : ρ = density (fun _ => 1) v := by simp [density,e]
  refine ⟨_,_,f.symm ▸ waves r (fun _ => 1) v,each (fun _ => zero_le_one) v,?_⟩
  have g := h.normalized
  rw [e,Matrix.trace_sum] at g
  have a : (∑ i, weight (v i)) = 1 := by
    apply Complex.ofReal_injective
    simpa only [trace_ray,Complex.ofReal_sum,Complex.ofReal_one] using g
  apply le_trans _ a.le
  refine sum_le_sum fun i _ => ?_
  rw [one_mul,← extract]
  exact Stationary.contraction encode iso _

theorem constraint (p : ∀ i, 0 ≤ w i) (d : (∑ i, w i) = 1)
    (a : ∀ i, size (code (v i)) ≤ 1) : Region (mass w v) (tones w v) := by
  have e := add_le_add (triangle p v false) (triangle p v true)
  rw [← sum_add_distrib] at e
  simp only [← mul_add] at e
  refine ⟨each p v,e.trans (convex p d fun i => (both (a i)).1),?_⟩
  rw [add_assoc]
  refine (add_le_add_left e _).trans ?_
  rw [mass,← sum_add_distrib]
  simp only [← mul_add]
  exact convex p d fun i => by rw [← add_assoc]; exact (both (a i)).2

theorem separable (r : ℝ) (h : Separable ρ) :
    ∃ m z, Fits r ρ m z ∧ Region m z := by
  obtain ⟨K,_,w,a,b,p,d,c,e,rfl⟩ := h
  exact ⟨_,_,waves r _ _,constraint p d fun i => small (c i) (e i)⟩

theorem necessary (d : 0 < r) (a : Fits r ρ m z) (h : Separable ρ) :
    Region m z := by
  obtain ⟨m',z',b,e⟩ := separable r h
  obtain ⟨rfl,rfl⟩ := unique d a b
  exact e

end ClockNetwork.SeparableClock
