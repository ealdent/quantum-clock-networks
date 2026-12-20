import Formal.ClockBandReadResult

/-!
Any prescribed open interval for each of finitely many
real levels admits a rationally independent choice. At
each step the old rational span is countable.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseDrift
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


theorem avoid (F : Z → ℝ) (h : s < t) :
    ∃ x ∈ Set.Ioo s t, x ∉ Submodule.span ℚ (Set.range F) := by
  apply Set.not_subset.mp
  intro m
  have b : (Set.Ioo s t).Countable := by
    refine (Set.countable_range (fun c : Z → ℚ => ∑ i, c i • F i)).mono ?_
    intro x a
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).mp (m a)
  have e := b.measure_zero MeasureTheory.volume
  rw [Real.volume_Ioo] at e
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' e

omit [Fintype Z] in
theorem choose_on (l u : Z → ℝ) (h : ∀ i, l i < u i) (S : Finset Z) :
    ∃ G : Z → ℝ, LinearIndepOn ℚ G (↑S : Set Z) ∧
      ∀ i ∈ S, G i ∈ Set.Ioo (l i) (u i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨l,by simp,by simp⟩
  | @insert i S p ih =>
    obtain ⟨F,a,b⟩ := ih
    obtain ⟨x,q,r⟩ := avoid (fun j : S => F j.val) (h i)
    let G := Function.update F i x
    have c : Set.EqOn F G ↑S := by
      intro j y
      exact (Function.update_of_ne (show j ≠ i by rintro rfl;exact p y) x F).symm
    refine ⟨G,?_,?_⟩
    · rw [Finset.coe_insert]
      apply (a.congr c).insert
      rw [← Set.image_congr c,Set.image_eq_range]
      simpa [G] using r
    intro j y
    rcases mem_insert.mp y with rfl|e
    · simpa [G] using q
    rw [← c e]
    exact b j e

theorem generic (l u : Z → ℝ) (h : ∀ i, l i < u i) :
    ∃ G : Z → ℝ, LinearIndependent ℚ G ∧ ∀ i, G i ∈ Set.Ioo (l i) (u i) := by
  obtain ⟨G,a,b⟩ := choose_on l u h univ
  exact ⟨G,linearIndepOn_univ.mp (by simpa using a),fun i => b i (mem_univ _)⟩

theorem detune (F : Z → ℝ) (b : 0 < δ) :
    ∃ G : Z → ℝ, LinearIndependent ℚ G ∧ ∀ i, F i < G i ∧ G i < F i + δ :=
  generic F (fun i => F i + δ) fun _ => lt_add_of_pos_right _ b

end ClockNetwork.PhaseDrift
