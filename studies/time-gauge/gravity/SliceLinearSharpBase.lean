import SliceLinearGroup
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A two-dimensional three-effect measurement with repeated geometry -/
noncomputable section
namespace ADM.Slice.Accuracy.Duplicate
open Pair Cone
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {u ε : ℝ}

abbrev H := EuclideanSpace ℂ Bool
abbrev Idx := Option Bool

def e (i : Bool) : H := EuclideanSpace.single i 1

@[simp] theorem e_apply (i j : Bool) : e i j = if j = i then 1 else 0 :=
  EuclideanSpace.single_apply i 1 j

@[simp] theorem e_norm (i : Bool) : ‖e i‖ = 1 := by simp [e]

@[simp] theorem e_inner (i : Bool) (x : H) : ⟪e i,x⟫_ℂ = x i := by
  rw [e, EuclideanSpace.inner_single_left, map_one, one_mul]

def scaled (c : ℝ) (v : H) : Op H :=
  (c:ℂ) • (innerSL ℂ v).smulRight v

@[simp] theorem scaled_apply (c : ℝ) (v x : H) :
    scaled c v x = ((c:ℂ) * ⟪v,x⟫_ℂ) • v := by
  rw [mul_smul]
  rfl

theorem scaled_self (c : ℝ) (v : H) : IsSelfAdjoint (scaled c v) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪scaled c v x,y⟫_ℂ = ⟪x,scaled c v y⟫_ℂ
  rw [scaled_apply,scaled_apply,inner_smul_left,inner_smul_right,map_mul,
    Complex.conj_ofReal,inner_conj_symm]
  ring

theorem scaled_pos {c : ℝ} (hc : 0 ≤ c) (v x : H) : 0 ≤ (⟪x,scaled c v x⟫_ℂ).re := by
  rw [scaled_apply,inner_smul_right,mul_assoc,← inner_conj_symm x v,
    Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_nonneg hc (Complex.normSq_nonneg _)

theorem e_real (r : ℝ) (i : Bool) (x : H) : ⟪r • e i,x⟫_ℂ = (r:ℂ) * x i := by
  rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, e_inner]

def A (u : ℝ) : Op H := scaled (1-u^2) (e false)

def B (u : ℝ) (b : Bool) : Op H :=
  scaled (1/2) ((((if b then u else -u):ℝ):ℂ) • e false + e true)

def effect (u : ℝ) : Idx → Op H
  | none => A u
  | some b => B u b

theorem effect_self (u : ℝ) (i : Idx) : IsSelfAdjoint (effect u i) := by
  cases i <;> apply scaled_self

theorem effect_pos (hu : 0 < u) (hs : u ≤ 1/2) (i : Idx) (x : H) :
    0 ≤ (⟪x,effect u i x⟫_ℂ).re := by
  cases i
  · exact scaled_pos (show 0 ≤ 1-u^2 by nlinarith) _ _
  exact scaled_pos (by norm_num : (0:ℝ) ≤ 1/2) _ _

theorem effect_total (u : ℝ) : ∑ i, effect u i = 1 := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  apply ContinuousLinearMap.ext
  intro x
  ext b
  cases b <;> simp [effect,A,B,inner_add_left,e_real] <;> ring

def device (hu : 0 < u) (hs : u ≤ 1/2) : Device Idx where
  H := H
  effect := effect u
  self := effect_self u
  pos := effect_pos hu hs
  total := effect_total u

#print axioms effect_self
#print axioms effect_pos
#print axioms effect_total
#print axioms device

end ADM.Slice.Accuracy.Duplicate
