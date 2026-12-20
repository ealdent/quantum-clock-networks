import Formal.ClockDateReaderSplit

/-!
Any binary measurement must pay for overlap through its two mistakes. For a uniform state on a subspace the coefficient is its rank.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateReader
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}


theorem binary (g : Effect T) (p : 0 ≤ c) (a : State ρ) (b : State σ)
    (e : Ceiling c ρ) (f : Ceiling c σ) :
    c*(ρ*σ).trace.re ≤ 2*(1-probability T ρ+probability T σ) := by
  obtain ⟨u,h⟩ := ProgramPacking.rays a.positive
  obtain ⟨v,k⟩ := ProgramPacking.rays b.positive
  apply (rows g u v p e f h k).trans
  have r := sum_le_sum (s:=univ) fun i _ => Apparatus.no g (u i)
  rw [sum_sub_distrib,PhaseAccuracy.mass (h ▸ a : State (∑ i, ray (u i)))] at r
  have t := sum_le_sum (s:=univ) fun j _ => Apparatus.yes g (v j)
  simp only [h,k,MixedReference.sum_prob,prob_ray]
  exact mul_le_mul_of_nonneg_left (add_le_add r t) (by norm_num)

def mistake (M : I → Operator Z) (U : I → Mat Z) (i : I) :=
  1-probability (M i) (U i)

def errors (M : I → Operator Z) (U : I → Mat Z) := ∑ i, mistake M U i

theorem nonnegative (h : Reservoir.POVM M) (q : State (U i)) :
    0 ≤ mistake M U i := sub_nonneg.mpr (PhaseAccuracy.valid q (h.1 i)).2

theorem column (h : Reservoir.POVM M) (q : State ρ) :
    ∑ i, probability (M i) ρ = 1 := by
  simp only [probability,← Complex.re_sum,← Matrix.trace_sum,← sum_mul,
    ← map_sum,h.2,LinearMap.toMatrix'_one,one_mul,q.normalized,Complex.one_re]

end ClockNetwork.DateReader
