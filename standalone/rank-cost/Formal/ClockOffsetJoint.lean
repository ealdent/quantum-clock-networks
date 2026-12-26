import Formal.ClockOffsetVacuum

/-!
Add the preparation penalty with coefficient a to the
original free energy. The intended state always remains
an eigenvector. Its place in the spectrum can change.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection
variable (A B : Family (ZMod d) X) (φ ψ : Source d)
variable (F : Operator (Device d X)) (a : ℝ)
def joint : Operator (Space d X) := liftDevice F + (a:ℂ) • law A B φ ψ
def value (u : Space d X → ℂ) := (dot u (joint A B φ ψ F a u)).re

theorem joint_sym (s : SymmetricOp F) : SymmetricOp (joint A B φ ψ F a) := by
  intro v w
  rw [← dual w _,joint,LinearMap.add_apply,LinearMap.smul_apply,dot_add_r,dot_scale_r,
    LinearMap.add_apply,LinearMap.smul_apply,dot_add_r,dot_scale_r,map_add,map_mul,
    Complex.conj_ofReal,dual,dual,lift_sym F s v w,symmetric A B φ ψ v w]

theorem components (u : Space d X → ℂ) :
    value A B φ ψ F a u = (dot u (liftDevice F u)).re + a * Offset.energy A B φ ψ u := by
  rw [value,joint,LinearMap.add_apply,LinearMap.smul_apply,dot_add_r,dot_scale_r,implements,
    Complex.add_re,← Complex.ofReal_mul,Complex.ofReal_re]

variable {E : ℝ} (s : Conserving A B F E) (h : weight φ = 1) (k : weight ψ = 1)
include s
theorem encoded_sector (z : Policy d) :
    Eigen (liftDevice F) E (encode A B z) := by
  funext t
  rcases t with ⟨p,l,x⟩
  change row (liftDevice F _) p l x = ((E:ℂ) • row (encode A B z) p l) x
  rw [slice,solution,map_smul,← intended,
    show F (carry A B p l (initialState A B)) = _ from sector A B F s _ s.init p l,smul_comm]

include h k
theorem target_sector :
    Eigen (joint A B φ ψ F a) E (prepare A B φ ψ) := by
  have g := (selection A B φ ψ h k).2.2.2.1
  rw [Eigen,Complex.ofReal_zero,zero_smul] at g
  rw [Eigen,joint,LinearMap.add_apply,LinearMap.smul_apply,g,smul_zero,add_zero]
  exact encoded_sector A B F s _

end ClockNetwork.Offset
