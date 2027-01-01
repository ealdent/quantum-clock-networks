import LapseFirstSpatial

/-! # Moving a finite paired average through the state integral -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A D : Ω → R →ₗ[ℝ] ℝ}
  {d : Cap.Density Ω} {κ β : ℝ}
  {l m : R} (P : Patch l m)

theorem integrate_pairs (f : ℕ → Ω → ℝ) (h : ∀ n, Integrable (f n) μ) (N : ℕ) :
    Integrable (fun z => pairSum (fun n => f n z) N) μ ∧
      pairSum (fun n => ∫ z, f n z ∂μ) N =
        ∫ z, pairSum (fun n => f n z) N ∂μ := by
  have hi (k) : Integrable (fun z => ∑ n ∈ range k, f n z) μ :=
    integrable_finset_sum _ fun n _ => h n
  have hh (k) : Integrable (fun z =>
      (∑ n ∈ range k, f n z) + ∑ n ∈ range (k+1), f n z) μ := (hi k).add (hi _)
  constructor
  · exact integrable_finset_sum _ fun k _ => hh k
  · unfold pairSum
    rw [integral_finset_sum _ (fun k _ => hh k)]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_add (hi k) (hi (k+1)),integral_finset_sum _ (fun n _ => h n),
      integral_finset_sum _ (fun n _ => h n)]

theorem measured_total (N : ℕ) (z : Ω) :
    pairSum (fun n => measured P u A D n z) N =
      D z (aggregate P (A z) N) * ρ u.ψ.val z := by
  rw [aggregate,map_pair]
  simp only [measured,pairSum,add_mul,sum_mul]

def paired {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (s : Array 1 E)
    (N : ℕ) := pairSum (fun n => s.skew (ray n) 0 / Band.r n) N

theorem integrated (h : Edges P u A D β) (N : ℕ) :
    let g z := D z (aggregate P (A z) N) * ρ u.ψ.val z
    Integrable g μ ∧ paired (P.probes u) N = β/2 * ∫ z, g z ∂μ := by
  have hi := integrate_pairs _ (fun n => (h n).1) N
  simp only [measured_total] at hi
  dsimp only
  refine ⟨hi.1,?_⟩
  simp only [paired,fun n => (h n).2,pair_mul,hi.2]

#print axioms integrate_pairs
#print axioms measured_total
#print axioms integrated

end ADM.LapseShell.First
