import Formal.ClockStorageDisplacement

/-!
A visible displacement is the energy difference of two eigenvectors
connected by the target. The associated constant is scale invariant.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

structure Link (H P : Operator X) where
  u : X → ℂ
  v : X → ℂ
  x : ℝ
  y : ℝ
  first : Eigen H x u
  second : Eigen H y v
  visible : dot u (P v) ≠ 0

def Law.closeBy (p : Law I) (g t : ℝ) :=
  ∀ (A : Set ℝ) (x : ℝ), |p.mass A (x+g) - p.mass A x| ≤ t

namespace Link
variable {H P : Operator X} (L : Link H P)
def gap := L.x - L.y
def factor := 2 * Real.sqrt (weight L.u * weight L.v) / ‖dot L.u (P L.v)‖

theorem nonneg : 0 ≤ L.factor :=
  div_nonneg (by positivity) (norm_nonneg _)

variable {r : Reference Y} (B : Reservoir.Basis r.law I)
theorem displacement (s : SymmetricOp H) (b : Sharp P) {ε : ℝ}
    (l : 0 ≤ ε) (z : reads H P r ε) : (law r B).closeBy L.gap (L.factor * Real.sqrt ε) := by
  intro A t
  have m := variation B s b L.first L.second l z {w | w + (t-L.y) ∈ A}
  rw [← Law.shift,← Law.shift,show t-L.y+L.x=t+L.gap by unfold gap;ring,
    sub_add_cancel] at m
  rw [factor,div_mul_eq_mul_div,le_div_iff₀ (norm_pos_iff.mpr L.visible),mul_comm]
  exact m
end Link

end ClockNetwork.Storage
