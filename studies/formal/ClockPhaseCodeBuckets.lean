import Formal.ClockDensityDense

/-!
Collect repeated frequencies. Any second list respecting all
ties can be evaluated with the very same grouped coefficients.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Storage Density
open scoped ComplexConjugate
variable {Y : Type} [Fintype Y] {ω ν : Y → ℝ}

def Respects (ω ν : Y → ℝ) := ∀ i j, ω i = ω j → ν i = ν j

def grouped (ω : Y → ℝ) (c : Y → ℂ) (x : Set.range ω) :=
  ∑ j ∈ univ with Set.rangeFactorization ω j = x, c j

def lift (ω ν : Y → ℝ) (x : Set.range ω) := ν x.property.choose

theorem compile (h : Respects ω ν) (c : Y → ℂ) (t : ℝ) :
    Density.wave (lift ω ν) (grouped ω c) t = Density.wave ν c t := by
  unfold Density.wave grouped
  conv_rhs => rw [← sum_fiberwise univ (Set.rangeFactorization ω)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i d => ?_
  have e : ω i = x.val := congrArg Subtype.val (mem_filter.mp d).2
  rw [lift,h _ _ (x.property.choose_spec.trans e.symm)]

theorem original (ω : Y → ℝ) (c : Y → ℂ) (t : ℝ) :
    Density.wave (fun x : Set.range ω => x.val) (grouped ω c) t = Density.wave ω c t := by
  have h : lift ω ω = (fun x : Set.range ω => x.val) :=
    funext fun x => x.property.choose_spec
  rw [← h]
  exact compile (fun _ _ e => e) _ _

end ClockNetwork.PhaseCode
