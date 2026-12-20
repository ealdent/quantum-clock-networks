import Formal.ClockWindowCertScale

/-!
Characterize normalized containing spans for the actual 28 levels.
An arbitrary number of outcomes is allowed on the necessary side.
The converse uses at most 745 distinct readings for either sign of a.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Real
variable {A G I : Type} [Fintype A]
variable {E : I → ℝ} {a L H r : ℝ} {ω : G → ℝ}

open Spectrum

def possible (a : ℝ) : Set ℝ :=
  {T | ∃ (J : Type) (_ : Fintype J) (R : Rule levels a J) (L H : ℝ),
    |a| * (H-L) = T ∧ ∀ i, R.time i ∈ Set.Icc L H}

theorem pairs : FromPairs levels (gap 1) := by
  intro g
  have q := (mem_filter.mp (mem_sdiff.mp g.property).1).2
  refine ⟨g.val.1,g.val.2,ne_of_gt q,?_⟩
  rw [gap,one_mul,abs_of_pos (sub_pos.mpr (ordered q))]

theorem build (h : a ≠ 0) (f : feasible (gap 1) r) :
    ∃ (J : Type) (_ : Fintype J) (R : Rule levels a J),
      28 ≤ Fintype.card J ∧ Fintype.card J ≤ 745 ∧ Function.Injective R.time ∧
      ∀ i, R.time i ∈ Set.Icc (-(r/|a|)) (r/|a|) := by
  obtain ⟨J,k,R,b,d,y⟩ := sufficient h (all_gaps 1) f
  rw [count] at b
  exact ⟨J,k,R,by simpa using R.at_least,b,d,y⟩

theorem criterion (h : a ≠ 0) {T : ℝ} :
    T ∈ possible a ↔ 0 ≤ T ∧ feasible (gap 1) (T/2) := by
  constructor
  · rintro ⟨J,k,R,L,H,rfl,w⟩
    obtain ⟨i⟩ := inhabited R
    exact ⟨mul_nonneg (abs_nonneg _) (sub_nonneg.mpr ((w i).1.trans (w i).2)),
      necessary R pairs w (by linarith)⟩
  · intro d
    obtain ⟨J,k,R,_,_,_,w⟩ := build h d.2
    refine ⟨J,k,R,_,_,?_,w⟩
    have u := abs_ne_zero.mpr h
    field_simp
    ring

end ClockNetwork.WindowCert
