import Formal.ClockApparatusResponse
import Formal.ClockApparatusLocal

/-!
A reference of zero energy variance produces invariant
effects. Even a coherent test on the complete joint space
cannot yield local information with this reference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Offset
variable (r : Reference Y) (H M : Operator X)

theorem stationary (s : SymmetricOp H) (t : SymmetricOp M) (f : r.realizes H M)
    (z : r.variance = 0) : Commute H M := by
  apply LinearMap.ext
  intro v
  apply equal
  intro u
  have c := spread r H M s t f u v
  rw [z,zero_mul,zero_mul] at c
  rw [Module.End.mul_apply,Module.End.mul_apply,s u,t u]
  exact sub_eq_zero.mp (show bracket H M u v = 0 from by nlinarith)

variable (a : ℝ) (φ ψ : Source d)
variable {G : Operator X} {δ : ℝ} (P : Pair G δ)

theorem powerless (s : SymmetricOp G) (g : a ≠ 0) (z : r.variance = 0)
    {m : ℕ} [NeZero m] (Q : Meter m (Flag.Window d)) (t : permitted r a φ ψ P Q) (i : ZMod m) :
    ∃ c : ℂ, ∀ v, Flag.effect Q i v = c • v := by
  have e := stationary r _ _ (system_herm φ ψ P a s)
    (Flag.lift_symmetric _ (Flag.hermitian Q i)) (t i) z
  exact (Flag.scalar_iff (left P d) (right P d) φ ψ _ g _ (Flag.hermitian Q i)).mp e

end ClockNetwork.Apparatus
