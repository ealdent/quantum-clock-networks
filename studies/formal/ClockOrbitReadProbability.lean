import Formal.ClockOrbitReadLaw

/-!
Conservation of the common diagonal multipliers makes
the entire distribution independent of the phase origin.
It is enough to calculate at unit phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrbitRead
open Readout Resonance Register Offset Apparatus Grouped

open CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

-- Use the same classical equality instances as in Batch.chance and BinarySign.mat.
attribute [-instance] Subtype.instDecidableEq Fintype.decidablePiFintype

variable {a : I → ℝ}

theorem coefficients (g : Legal H M) {x y : I → Z} (e : mat M x y ≠ 0) (d : Z → ℂ) :
    tag d x = tag d y := by
  have r := congrFun (congrFun (g.2 d).eq x) y
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (mat M x y)] at r
  exact mul_right_cancel₀ e r

omit [Fintype Z] in
theorem phases (F : Z → ℝ) (a : I → ℝ) (f : Bool) (d : Z → ℂ) (x : I → Z) :
    Batch.phase (schedule F a f d) x = tag d x * Batch.phase (schedule F a f 1) x := by
  simp only [Batch.phase,schedule,tag,Pi.one_apply,one_mul,prod_mul_distrib]

theorem blind (g : Legal H M) (p : UnitPhases d) (F : Z → ℝ) (ρ : Mat Z)
    (a : I → ℝ) (f : Bool) : Batch.chance M F ρ a d f = Batch.chance M F ρ a 1 f := by
  rw [Batch.chance,Batch.chance,Epoch.total,Epoch.total]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases b : mat M i j = 0
  · rw [b,zero_mul,zero_mul]
  have u : UnitPhases (tag (I:=I) d) := Batch.norm (p := fun _ => d) (fun _ => p)
  have r := unit_cancel u i
  simp only [Batch.input,EnergyShell.rotate,phases F a f d,← coefficients g b d,map_mul]
  congr 2
  linear_combination (Batch.phase (schedule F a f 1) j * plain ρ I j i *
    conj (Batch.phase (schedule F a f 1) i)) * r

omit [Fintype Z] in
theorem one : UnitPhases (1 : Z → ℂ) := fun _ => by simp

end ClockNetwork.OrbitRead
