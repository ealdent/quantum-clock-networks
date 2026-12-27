import Formal.ClockMonitorAdvantage

/-!
A complete energy basis converts the clock into a
list of real labels. Repetitions are permitted, including
the full multiplicity of every eigenspace.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

structure Basis (H : Operator X) (I : Type) [Fintype I] [DecidableEq I]
    extends Family I X where
  energy : I → ℝ
  eigen : ∀ i, Eigen H (energy i) (vec i)
  full : ∀ u, expand vec (toFamily.coefficients u) = u

variable {H : Operator X} (B : Basis H I)
def component (u : X → ℂ) := B.toFamily.coefficients u
def synth : Offset.Map I X where
  toFun := expand B.vec
  map_add' u v := funext fun x => by simp [expand,add_mul,sum_add_distrib]
  map_smul' a u := funext fun x => by simp [expand,mul_sum,mul_assoc]

theorem decode (u : X → ℂ) : synth B (component B u) = u := B.full u
theorem unitary (u v : I → ℂ) : dot (synth B u) (synth B v) = dot u v :=
  B.toFamily.coordinates v u
theorem parseval (u v : X → ℂ) : dot (component B u) (component B v) = dot u v := by
  rw [← unitary B,decode,decode]

theorem diagonalize (u : X → ℂ) (i : I) :
    component B (H u) i = (B.energy i:ℂ) * component B u i := by
  have c : H u = expand B.vec (fun i => component B u i * B.energy i) := by
    rw [← apply_expansion _ _ H B.energy B.eigen,show expand B.vec (component B u) = u from B.full u]
  rw [c,mul_comm]
  exact B.toFamily.component _ i

theorem norm_synth (u : I → ℂ) : weight (synth B u) = weight u := by
  apply Complex.ofReal_injective
  rw [← dot_self,unitary,dot_self]

end ClockNetwork.Reservoir
