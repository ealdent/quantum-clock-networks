import Formal.ClockFiniteDialRule

/-!
Use the 378 unordered pairs of the 28 actual energies. Six differences
among the integer levels are redundant, leaving 372 coordinates.
This upper bound does not require a generic spectrum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum
abbrev PairIndex := Fin 28 × Fin 28

def repeated : Finset PairIndex :=
  {(12,7),(16,7),(21,7),(16,12),(21,12),(21,16)}

def labels : Finset PairIndex := univ.filter (fun p : PairIndex => p.2 < p.1) \ repeated

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem count : Fintype.card labels = 372 := by
  rw [Fintype.card_coe]
  decide

def gap (a : ℝ) (p : labels) := a * (levels p.val.1 - levels p.val.2)

theorem nonzero {a : ℝ} (h : a ≠ 0) (p : labels) : gap a p ≠ 0 := by
  have b := (mem_sdiff.mp p.property).1
  have c := (mem_filter.mp b).2
  exact mul_ne_zero h (sub_ne_zero.mpr (ordered c).ne')

theorem repeat_value (p : PairIndex) (m : p ∈ repeated) :
    ∃ g : labels, levels g.val.1 - levels g.val.2 = levels p.1 - levels p.2 := by
  simp only [repeated,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨⟨(7,0),by simp [labels,repeated]⟩,?_⟩
    change (1:ℝ)-0 = 2-1
    norm_num
  · refine ⟨⟨(12,0),by simp [labels,repeated]⟩,?_⟩
    change (2:ℝ)-0 = 3-1
    norm_num
  · refine ⟨⟨(16,0),by simp [labels,repeated]⟩,?_⟩
    change (3:ℝ)-0 = 4-1
    norm_num
  · refine ⟨⟨(7,0),by simp [labels,repeated]⟩,?_⟩
    change (1:ℝ)-0 = 3-2
    norm_num
  · refine ⟨⟨(12,0),by simp [labels,repeated]⟩,?_⟩
    change (2:ℝ)-0 = 4-2
    norm_num
  refine ⟨⟨(7,0),by simp [labels,repeated]⟩,?_⟩
  change (1:ℝ)-0 = 4-3
  norm_num

theorem all_gaps (a : ℝ) : Covers levels a (gap a) := by
  have k (i j : Fin 28) (h : j < i) : ∃ g, gap a g = a*(levels i-levels j) := by
    by_cases q : (i,j) ∈ repeated
    · obtain ⟨g,e⟩ := repeat_value _ q
      exact ⟨g,congrArg (a * ·) e⟩
    exact ⟨⟨(i,j),mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,q⟩⟩,rfl⟩
  intro i j m
  rcases m.lt_or_gt with h|h
  · obtain ⟨g,z⟩ := k j i h
    exact ⟨g,Or.inr (by rw [z]; ring)⟩
  obtain ⟨g,z⟩ := k i j h
  exact ⟨g,Or.inl z⟩

theorem clock_rule {a : ℝ} (h : a ≠ 0) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A), Fintype.card A ≤ 745 ∧
      Function.Injective R.time ∧ ∀ k, R.time k ∈ Set.Icc 0 (length (gap a) univ) := by
  simpa only [count] using finite (all_gaps a) (nonzero h)

end ClockNetwork.FiniteDial
