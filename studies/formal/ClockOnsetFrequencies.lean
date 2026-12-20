import Formal.ClockOnsetWeight

/-!
A common support of at most 745 signed frequencies works for
all 28-band preparations at a fixed coupling. Changing the
observable or the initial data does not enlarge this support.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

variable {I G : Type} [Fintype I] [Fintype G]
variable {E : I → ℝ} {a : ℝ} {ω : G → ℝ}

def frequencies (ω : G → ℝ) := insert 0 (univ.image ω ∪ univ.image fun i => -ω i)

theorem count (ω : G → ℝ) : (frequencies ω).card ≤ 2*Fintype.card G+1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  rw [two_mul]
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_image_le.trans_eq card_univ) (card_image_le.trans_eq card_univ)

omit [Fintype I] in
theorem contains (h : FiniteDial.Covers E a ω) (i j : I) :
    a*(E i-E j) ∈ frequencies ω := by
  by_cases g : i = j
  · simp [g,frequencies]
  obtain ⟨r,p|p⟩ := h i j g
  · exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨r,mem_univ _,p⟩))
  exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨r,mem_univ _,by rw [p,neg_neg]⟩))

def beats (a : ℝ) := frequencies (FiniteDial.gap a)

theorem clock_count (a : ℝ) : (beats a).card ≤ 745 := by
  simpa only [FiniteDial.count] using count (FiniteDial.gap a)

theorem clock_frequency {X : Type} [Fintype X] {K P : Operator X}
    (B : Bands K Spectrum.levels) (s : SymmetricOp P) (u : X → ℂ) (a b : ℝ) :
    Limited (beats a) (fun t => mean P (Stationary.flow B a b t u)) :=
  orbit B s u a b (contains (FiniteDial.all_gaps a))

end ClockNetwork.Onset
