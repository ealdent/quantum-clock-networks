import Formal.ClockSelectorGap

/-!
Subtract the target amplitude. The other part has the full
excess energy, even when the original vector is unnormalized.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {X : Type} [Fintype X] {m : ℕ}

open scoped ComplexConjugate
variable (A : Operator X) (e : ℝ) (w u : X → ℂ) (q : weight w = 1)

def removed := u - dot w u • w

include q
theorem perpendicular : dot w (removed w u) = 0 := by
  rw [removed,dot_sub_r,dot_scale_r,dot_self,q,Complex.ofReal_one,mul_one,sub_self]

theorem removed_mass : weight (removed w u) = weight u - Complex.normSq (dot w u) := by
  apply Complex.ofReal_injective
  rw [← dot_self,Complex.ofReal_sub]
  calc
    _ = dot u (removed w u) := by
      change dot (u - dot w u • w) (removed w u) = _
      rw [dot_sub_l,dot_scale_l,perpendicular w u q,mul_zero,sub_zero]
    _ = _ := by
      rw [removed,dot_sub_r,dot_self,dot_scale_r,← dual w u,Complex.mul_conj]

theorem removed_energy (s : SymmetricOp A) (h : Eigen A e w) :
    (dot (removed w u) (A (removed w u))).re =
      (dot u (A u)).re - e * Complex.normSq (dot w u) := by
  have f : dot w (A (removed w u)) = 0 := by
    rw [s,show A w = _ from h,dot_scale_l,perpendicular w u q,mul_zero]
  change (dot (u - dot w u • w) (A (removed w u))).re = _
  rw [dot_sub_l,dot_scale_l,f,mul_zero,sub_zero,removed,map_sub,map_smul,show A w = _ from h,
    dot_sub_r,dot_scale_r,dot_scale_r,← dual w u,← mul_assoc,mul_comm (dot w u),
    mul_assoc,Complex.mul_conj,← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re]

end ClockNetwork.Selection
