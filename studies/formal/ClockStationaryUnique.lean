import Formal.ClockStationaryPinch

/-!
Stationary statistics determine a unique conserved effect.
Interference between equal-energy vectors is part of those statistics.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

variable {E : I → ℝ} (B : Bands H E) {M N : Operator X}

theorem by_mean (m : SymmetricOp M) (t : SymmetricOp N)
    (h : ∀ u, mean M u = mean N u) : M = N := by
  apply LinearMap.ext
  intro u
  apply Apparatus.equal
  intro v
  have k := h (v+u)
  rw [polarization M m,polarization N t,h v,h u] at k
  linarith only [k]

theorem fixed (m : SymmetricOp M) (c : Commute H M) : pinch B M = M := by
  apply LinearMap.ext
  intro u
  rw [pinch,LinearMap.sum_apply]
  have e (i : I) : (B.part i * M * B.part i) u = M (B.part i u) := by
    rw [Module.End.mul_apply,Module.End.mul_apply,
      commute_apply _ _ (B.commute M m c.symm i),B.idem]
  simp only [e,← map_sum,B.total]

def restricted (H M N : Operator X) :=
  ∀ (x : ℝ) (u : X → ℂ), Eigen H x u → mean N u = mean M u

theorem unique (m : Effect M) (t : Effect N) (c : Commute H N) (h : restricted H M N) :
    N = pinch B M := by
  apply by_mean t.herm (effect B M m).herm
  intro u
  rw [← fixed B t.herm c,pinched,pinched]
  exact sum_congr rfl fun i _ => h _ _ (B.value i u)

end ClockNetwork.Stationary
