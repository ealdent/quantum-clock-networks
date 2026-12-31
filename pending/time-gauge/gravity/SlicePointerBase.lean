import SliceBlockBase
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-! # Two explicit unitary settings with a prescribed Hermitian average -/
noncomputable section
namespace ADM.Slice.Pointer
open Pair ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate InnerProduct Real
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1400000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev Gate (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  E ≃ₗᵢ[ℂ] E

structure Code (A : Op E) where
  gate : Bool → Gate E
  pair : ∀ x : E, gate false x + gate true x = A x + A x

variable {A : Op E}

open scoped ContinuousFunctionalCalculus
local instance : CStarAlgebra (Op E) where

def disc (A : Op E) : Op E := cfc (fun t : ℝ => Real.sqrt (1-t*t)) A

theorem disc_self (A : Op E) : IsSelfAdjoint (disc A) := IsSelfAdjoint.cfc

theorem disc_comm (ha : IsSelfAdjoint A) : A * disc A = disc A * A := by
  have he (g : ℝ → ℝ) (hg : Continuous g) : A * cfc g A = cfc g A * A := by
    calc
      _ = cfc (fun t : ℝ => t * g t) A := by rw [cfc_mul (fun t => t) g A (by fun_prop) hg.continuousOn,
        cfc_id' ℝ A ha]
      _ = cfc (fun t : ℝ => g t * t) A := by simp only [mul_comm]
      _ = _ := by rw [cfc_mul g (fun t => t) A hg.continuousOn (by fun_prop),cfc_id' ℝ A ha]
  exact he _ (by fun_prop)

theorem disc_sq (ha : IsSelfAdjoint A) (hn : ‖A‖ ≤ 1) : disc A * disc A = 1 - A*A := by
  rcases subsingleton_or_nontrivial E with h|h
  · exact Subsingleton.elim _ _
  unfold disc
  rw [← cfc_mul _ _ _ (by fun_prop) (by fun_prop)]
  calc
    _ = cfc (fun t : ℝ => 1 - t*t) A := by
      apply cfc_congr
      intro t ht
      have h₁ : |t| ≤ 1 := (Real.norm_eq_abs _).symm.trans_le
        ((spectrum.norm_le_norm_of_mem ht).trans hn)
      exact Real.mul_self_sqrt (sub_nonneg.mpr (by nlinarith [abs_le.mp h₁]))
    _ = _ := by
      rw [cfc_sub _ _ _ (by fun_prop) (by fun_prop),cfc_mul _ _ _ (by fun_prop) (by fun_prop),
        cfc_const_one ℝ A ha,cfc_id' ℝ A ha]

def unit (A : Op E) := A + Complex.I • disc A

theorem unit_adj (ha : IsSelfAdjoint A) : (unit A)† = A - Complex.I • disc A := by
  rw [unit,← star_eq_adjoint,star_add,star_smul,ha.star_eq,(disc_self A).star_eq]
  simp [sub_eq_add_neg]

theorem unit_left (ha : IsSelfAdjoint A) (hn : ‖A‖ ≤ 1) : (unit A)† * unit A = 1 := by
  rw [unit_adj ha,unit,sub_mul,mul_add,mul_add,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,smul_smul,Complex.I_mul_I,disc_comm ha,disc_sq ha hn,neg_smul,one_smul]
  abel

theorem unit_right (ha : IsSelfAdjoint A) (hn : ‖A‖ ≤ 1) : unit A * (unit A)† = 1 := by
  rw [unit_adj ha,unit,add_mul,mul_sub,mul_sub,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,smul_smul,Complex.I_mul_I,disc_comm ha,disc_sq ha hn,neg_smul,one_smul]
  abel

def forward (ha : IsSelfAdjoint A) (hn : ‖A‖ ≤ 1) : Gate E where
  toFun := unit A
  invFun := (unit A)†
  left_inv x := by rw [← mul_apply,unit_left ha hn,one_apply]
  right_inv x := by rw [← mul_apply,unit_right ha hn,one_apply]
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := (unit A).norm_map_iff_adjoint_comp_self.mpr (unit_left ha hn)

def encode (ha : IsSelfAdjoint A) (hn : ‖A‖ ≤ 1) : Code A where
  gate b := if b then (forward ha hn).symm else forward ha hn
  pair x := by
    change unit A x + ((unit A)†) x = _
    rw [unit_adj ha,unit,add_apply,sub_apply]
    abel

#print axioms unit_left
#print axioms encode
end ADM.Slice.Pointer
