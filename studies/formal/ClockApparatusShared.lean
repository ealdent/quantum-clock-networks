import Formal.ClockApparatusResponse
import Formal.ClockApparatusLocal

/-!
Removing the commuting free and private terms leaves just
the preparation tests in the effective commutator. The
source vectors can be arbitrary.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Offset Selection
variable (φ ψ : Source d) (a : ℝ) {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (s : SymmetricOp G) (M : Operator (Flag.Window d)) (t : SymmetricOp M)
variable (u v : Space d (Bank d X) → ℂ)
def imbalance (A B : Family (ZMod d) X) (M : Operator (Flag.Window d))
    (u v : Space d X → ℂ) :=
  (dot (tests A B u) (tests A B (Flag.lift M X v))).re -
    (dot (tests A B (Flag.lift M X u)) (tests A B v)).re

include s t
theorem shared_part :
    bracket (system φ ψ P a) (Flag.lift M _) u v =
      a * imbalance (left P d) (right P d) M u v := by
  have f := Flag.free M (independentOp (copies G (Slots d)))
  have j := Flag.separate_sources (X:=Bank d X) M t true φ
  have k := Flag.separate_sources (X:=Bank d X) M t false ψ
  rw [bracket,← system_herm φ ψ P a s u,← Flag.lift_symmetric M t u]
  simp only [system,Offset.joint,deviceEnergy,Offset.law,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,commute_apply _ _ f,commute_apply _ _ j,commute_apply _ _ k]
  simp only [dot_add_r,dot_scale_r]
  rw [Flag.lift_symmetric M t u (gram (tests (left P d) (right P d)) v)]
  simp only [Offset.form,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,imbalance]
  ring

theorem shared_bound (r : Reference Y)
    (g : r.realizes (system φ ψ P a) (Flag.lift M _)) :
    (a*imbalance (left P d) (right P d) M u v)^2 ≤ r.variance * weight u * weight v := by
  rw [← shared_part φ ψ a P s M t]
  exact spread r _ _ (system_herm φ ψ P a s) (Flag.lift_symmetric M t) g u v

end ClockNetwork.Apparatus
