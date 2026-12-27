import Formal.ClockStationaryDial

/-!
For a free-energy eigenstate the normalized conditional path solves
the full Schrödinger equation. Its rank-one density matrix solves
the von Neumann equation in the same parameter.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {K F M : Operator X} {E : I → ℝ} (B : Bands K E)

variable (a b : ℝ) (f : SymmetricOp F) (c : Commute F K)
variable {u : X → ℂ} (q : Eigen F b u)
include f c q

theorem wave :
    Schrodinger (F+(a:ℂ) • K) (fun t => flow B a b t u) := by
  let v := fun i => B.part i u
  have e (i : I) : Eigen (F+(a:ℂ) • K) (b+a*E i) (v i) := by
    unfold v
    rw [Eigen,LinearMap.add_apply,LinearMap.smul_apply,← commute_apply _ _ (B.commute F f c i),
      q,map_smul,B.value,smul_smul,← add_smul,Complex.ofReal_add,Complex.ofReal_mul]
  have r : (fun t => flow B a b t u) =
      run v (fun i => b+a*E i) (fun _ => 1) := by
    funext t
    simp only [flow,LinearMap.sum_apply,LinearMap.smul_apply,run,expand_eq,one_mul,v]
  rw [r]
  exact Register.solves _ _ _ _ e

theorem density :
    DensityRun (F+(a:ℂ) • K)
      (fun t => Resonance.projector (flow B a b t u) (flow B a b t u)) :=
  projector_run _ _ (wave B a b f c q)

end ClockNetwork.Stationary
