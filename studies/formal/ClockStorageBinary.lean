import Formal.ClockStoragePower

/-!
Interpret every orthogonal projection as the first effect of a
normalized binary experiment. Uniform fallback costs half its rate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

open Reservoir Selection
variable {P F : Operator X} (b : Sharp P)
def choice (P : Operator X) (i : ZMod 2) := if i=0 then P else 1-P

omit [Fintype X] in
theorem respects (h : Commute F P) (i : ZMod 2) : Commute F (choice P i) := by
  unfold choice
  split
  · assumption
  exact (Commute.one_right _).sub_right h

include b
theorem yes_effect : Effect P := by
  refine ⟨b.herm,fun u => ?_,fun u => ?_⟩
  · rw [b.probability]
    exact weight_nn _
  rw [b.probability]
  exact (le_add_of_nonneg_right (weight_nn _)).trans_eq (b.split u)

theorem binary : POVM (choice P) := by
  constructor
  · intro i
    unfold choice
    split
    · exact yes_effect b
    have m (u : X → ℂ) : mean (1-P) u = weight u - mean P u := by
      rw [mean,LinearMap.sub_apply,Module.End.one_apply,dot_sub_r,dot_self,Complex.sub_re,
        Complex.ofReal_re]
      rfl
    constructor
    · intro u v
      rw [LinearMap.sub_apply,LinearMap.sub_apply,Module.End.one_apply,Module.End.one_apply,
        dot_sub_l,dot_sub_r,b.herm]
    · intro u
      rw [m]
      exact sub_nonneg.mpr ((yes_effect b).upper _)
    intro u
    rw [m]
    exact sub_le_self _ ((yes_effect b).lower _)
  rw [show (univ:Finset (ZMod 2)) = {0,1} by decide]
  simp [choice]

theorem diluted (n : ℕ) [NeZero n] (u : X → ℂ) :
    |mean (mixed 2 (quality n) P) u - mean P u| ≤ Reservoir.error n 2 / 2 * weight u := by
  have a := (quality_iv n).2
  have h := balance (m:=2) (quality n) a
  norm_num only [Nat.cast_ofNat] at h
  have k : 0 ≤ Reservoir.error n 2 := error_nn _ _
  have m : mean (mixed 2 (quality n) P) u =
      Reservoir.signal (quality n) 2 * mean P u + dust (quality n) 2 * weight u := by
    rw [mixed,mean,LinearMap.add_apply,dot_add_r,LinearMap.smul_apply,LinearMap.smul_apply,
      Module.End.one_apply,dot_scale_r,dot_scale_r,dot_self,Complex.add_re,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.ofReal_re]
    rfl
  rw [m,abs_le]
  have e := mul_le_mul_of_nonneg_left ((yes_effect b).upper u) k
  have t := mul_nonneg k ((yes_effect b).lower u)
  unfold Reservoir.error at e t ⊢
  constructor <;> linarith only [e,t,congrArg (fun x => x * weight u) h]

end ClockNetwork.Storage
