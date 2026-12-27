import Formal.ClockGroupedBands

/-!
Project onto a prescribed scalar energy in an arbitrary complete
energy basis. The projection does not split its eigenspace.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Reservoir Selection
variable {K : Operator X} (B : Reservoir.Basis K I)
def projector (t : ℝ) : Operator X where
  toFun u := synth B (fun i => if B.energy i=t then component B u i else 0)
  map_add' u v := by
    rw [← map_add]
    apply congrArg (synth B)
    funext i
    simp only [Reservoir.component,Family.coefficients,dot_add_r,Pi.add_apply]
    split <;> simp
  map_smul' c u := by
    rw [← map_smul]
    apply congrArg (synth B)
    funext i
    simp only [Reservoir.component,Family.coefficients,dot_scale_r,Pi.smul_apply,smul_eq_mul]
    split <;> simp

theorem coeff_eq {u v : X → ℂ} (h : ∀ i, component B u i = component B v i) : u=v := by
  rw [← Reservoir.decode B u,← Reservoir.decode B v,funext h]

variable (t : ℝ) (u : X → ℂ)
theorem coordinate (i : I) :
    component B (projector B t u) i = if B.energy i=t then component B u i else 0 :=
  B.toFamily.component (fun j => if B.energy j=t then component B u j else 0) i

theorem selfadjoint : SymmetricOp (projector B t) := by
  intro x y
  rw [← parseval B,← parseval B (projector B t x) y,dot,dot]
  refine sum_congr rfl fun i _ => ?_
  rw [coordinate,coordinate]
  split <;> simp

theorem part_eigen : Eigen K t (projector B t u) := by
  apply coeff_eq B
  intro i
  rw [diagonalize,show component B ((t:ℂ) • projector B t u) i =
    (t:ℂ)* component B (projector B t u) i from dot_scale_r ..,coordinate]
  split
  next h => rw [h]
  simp

theorem fixed (h : Eigen K t u) : projector B t u = u := by
  apply coeff_eq B
  intro i
  rw [coordinate]
  split
  · rfl
  next g =>
    have j := diagonalize B u i
    rw [h,show component B ((t:ℂ) • u) i = (t:ℂ)* component B u i from dot_scale_r ..] at j
    have e : (t:ℂ) ≠ B.energy i := by exact_mod_cast Ne.symm g
    exact ((mul_eq_zero.mp (show ((t:ℂ)-B.energy i) * component B u i=0 by
      rw [sub_mul,j,sub_self])).resolve_left (sub_ne_zero.mpr e)).symm

end ClockNetwork.Grouped
