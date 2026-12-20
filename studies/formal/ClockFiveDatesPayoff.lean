import Formal.ClockFiveDatesChain
import Formal.ClockOddMeterPhysical

/-!
The fixed two-stage decision gains the signed difference between the triangle and one ninth of the five-cycle. A binary relabelling makes this an absolute value.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}

def signed (r : Fin 5 → X → ℂ) := (triangle r).im - (chain r / 9).im

theorem value (u : Normal r) (v : Normal s) (k : Mirror r s) (p : Sparse r) :
    (mean (test X) (tensor r) + 1 - mean (test X) (tensor s))/2 =
      1/2 + signed r / Real.sqrt 3 := by
  have e : phase (initial X) (tensor s) = conj (phase (initial X) (tensor r)) := by
    rw [first_value u,first_value v]
    exact (chain_reflected k).1
  have a : bonus (initial X) (follow X) (tensor s) =
      conj (bonus (initial X) (follow X) (tensor r)) := by
    rw [distinct p,distinct (reflected p k),(chain_reflected k).2,map_div₀,map_ofNat]
  have h := gain (left_cycle X) (right_cycle X) ((tensor_weight u).trans (tensor_weight v).symm) e a
  rw [first_value u,distinct p] at h
  exact h

theorem constant (u : Normal r) (v : Normal s) (k : Mirror r s) (p : Sparse r)
    (e : BasisChange U) :
    RayFrame.chance (test X) r s U = 1/2 + signed r / Real.sqrt 3 := by
  let r' := fun i => U *ᵥ r i
  let s' := fun i => U *ᵥ s i
  have l : Mirror r' s' := fun i j => by simp only [r',s',preserve e,k _ _]
  have a : Sparse r' := by
    constructor <;> simp only [r',preserve e,p.a,p.b,p.c,p.d]
  have h : signed r' = signed r := by simp only [signed,r',triangle,chain,preserve e]
  rw [RayFrame.chance,RayFrame.rate,RayFrame.read,RayFrame.read,RayFrame.combine,RayFrame.combine,prob_ray,prob_ray]
  exact (value (still u e) (still v e) l a).trans (by rw [h])

theorem reverse (u : Normal r) (v : Normal s) (e : BasisChange U) :
    RayFrame.chance (1-M) r s U = 1 - RayFrame.chance M r s U := by
  unfold RayFrame.chance RayFrame.rate RayFrame.read
  rw [Epoch.other (RayFrame.prepared u e),Epoch.other (RayFrame.prepared v e)]
  ring

theorem reader (u : Normal r) (v : Normal s) (k : Mirror r s) (p : Sparse r) :
    ∃ M, Fits M ∧ ∀ U, BasisChange U →
      RayFrame.chance M r s U = 1/2 + |signed r|/Real.sqrt 3 := by
  rcases le_total 0 (signed r) with h|h
  · refine ⟨_,allowed X,fun _ e => ?_⟩
    rw [constant u v k p e,abs_of_nonneg h]
  refine ⟨1-test X,⟨Abstain.complement (allowed X).1,
    fun F => OddMeter.negative ((allowed X).2 F)⟩,fun _ e => ?_⟩
  rw [reverse u v e,constant u v k p e,abs_of_nonpos h]
  ring

end ClockNetwork.FiveDates
