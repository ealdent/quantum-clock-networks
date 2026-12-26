import Formal.ClockReservoirEndpoint

/-!
Give each energy index its own finite ladder. Distinct
indices shift different coordinates, so every cross term
picks up exactly two factors of the one-step overlap.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {I : Type} [Fintype I] [DecidableEq I] (n : ℕ) [NeZero n]

abbrev Rack (I : Type) (n : ℕ) := I → Fin n
def reference (I : Type) [Fintype I] := tensor (fun _ : I => wave n)
def axis (i k : I) := if i=k then rise n else stay n
def shift (i : I) := scatter (bundle (axis n i))
def quality (n : ℕ) := matchRate n ^ 2

theorem normal : weight (reference n I) = 1 := by
  apply Complex.ofReal_injective
  rw [← dot_self,reference,tensor_dot]
  simp only [dot_self,normalized,Complex.ofReal_one,prod_const_one]

omit [NeZero n] in
theorem shifted (i : I) : shift n i (reference n I) =
    tensor (fun k => scatter (axis n i k) (wave n)) := tensor_scatter (axis n i) (fun _ => wave n)

theorem overlap (i j : I) :
    dot (shift n i (reference n I)) (shift n j (reference n I)) =
      if i=j then 1 else (quality n:ℂ) := by
  rw [shifted,shifted,tensor_dot]
  by_cases g : i=j
  · subst j
    simp only [same,prod_const_one,if_true]
  rw [if_neg g,← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ _ (mem_erase.mpr
    ⟨Ne.symm g,mem_univ j⟩)]
  have z : ∏ k ∈ (univ.erase i).erase j, dot (scatter (axis n i k) (wave n))
      (scatter (axis n j k) (wave n)) = 1 := by
    apply prod_eq_one
    intro k h
    obtain ⟨a,b⟩ := mem_erase.mp h
    simp only [axis,if_neg (Ne.symm a),if_neg (Ne.symm (mem_erase.mp b).1),same]
  rw [z,one_mul]
  simp only [axis,if_true,if_neg g,if_neg (Ne.symm g),one_step,opposite,quality,
    Complex.ofReal_mul,sq]

theorem quality_iv : quality n ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,pow_le_one₀ (range_match n).1 (range_match n).2⟩

end ClockNetwork.Reservoir
