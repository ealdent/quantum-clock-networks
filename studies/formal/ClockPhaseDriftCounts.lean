import Formal.ClockPhaseDriftGeneric

/-!
The sums of rationally independent levels encode the
occupation counts in every finite tuple. Shifting all
levels by one constant does not change the partition.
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


def frequency (G : Z → ℝ) (x : I → Z) := ∑ k, G (x k)

def counts (x : I → Z) (i : Z) := #{k | x k = i}

theorem sum_counts (x : I → Z) (G : Z → ℝ) :
    (∑ i, (counts x i : ℚ) • G i) = frequency G x := by
  rw [frequency,← sum_fiberwise univ x]
  apply sum_congr rfl
  intro i _
  rw [show (∑ k with x k = i, G (x k)) = ∑ _k with x _k = i, G i from
    sum_congr rfl (fun k h => congrArg G (mem_filter.mp h).2)]
  simp [counts,Rat.smul_def]

theorem prod_counts (x : I → Z) (d : Z → ℂ) :
    (∏ i, d i ^ counts x i) = tag d x := by
  rw [tag,← prod_fiberwise univ x]
  apply prod_congr rfl
  intro i _
  rw [show (∏ k with x k = i, d (x k)) = ∏ _k with x _k = i, d i from
    prod_congr rfl (fun k h => congrArg d (mem_filter.mp h).2)]
  simp [counts]

theorem recover (b : LinearIndependent ℚ G) {x y : I → Z}
    (e : frequency G x = frequency G y) : counts x = counts y := by
  rw [← sum_counts,← sum_counts y] at e
  funext i
  exact Nat.cast_injective (R:=ℚ) (Fintype.linearIndependent_iffₛ.mp b _ _ e i)

theorem symmetric (b : LinearIndependent ℚ G) {x y : I → Z}
    (e : frequency G x = frequency G y) (d : Z → ℂ) : tag d x = tag d y := by
  rw [← prod_counts,← prod_counts y,recover b e]

omit [Fintype Z] in
theorem translate (G : Z → ℝ) (x : I → Z) (c : ℝ) :
    frequency (fun i => G i + c) x = frequency G x + Fintype.card I * c := by
  simp [frequency,sum_add_distrib]

end ClockNetwork.PhaseDrift
