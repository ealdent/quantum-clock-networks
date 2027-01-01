import LapsePhaseSpeed
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Localize the ratio away from zeros, including shared open zero sets -/
noncomputable section
namespace ADM.LapseShell.Phase
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3400

def step (f : R) : R :=
  ⟨fun x => Real.smoothTransition (eval x f),
    Real.smoothTransition.contDiff.comp (smooth f),
    fun i x => congrArg Real.smoothTransition (periodic f i x)⟩

def cut (l : R) (c : ℝ) : R := step ((2*c) • l - 1)

theorem cut_eval (l : R) (c : ℝ) (x : Point) :
    eval x (cut l c) = Real.smoothTransition (2*c*eval x l - 1) := by
  change Real.smoothTransition (eval x ((2*c) • l - 1)) = _
  rw [map_sub,map_smul,map_one,smul_eq_mul]

theorem cut_sign {l : R} {c : ℝ} {x : Point} (h : eval x (cut l c) ≠ 0) :
    0 < c * eval x l := by
  rw [cut_eval] at h
  by_contra! hg
  exact h (Real.smoothTransition.zero_of_nonpos (by linarith))

def safe (l : R) (c : ℝ) : R := l*l + step (1 - (2*c) • l)

theorem safe_nonzero (l : R) (c : ℝ) (x : Point) : eval x (safe l c) ≠ 0 := by
  rw [safe,map_add,map_mul]
  change _ + Real.smoothTransition (eval x (1 - (2*c) • l)) ≠ 0
  rw [map_sub,map_one,map_smul,smul_eq_mul]
  by_cases h : eval x l = 0
  · rw [h,mul_zero,mul_zero,sub_zero,Real.smoothTransition.one_of_one_le le_rfl,zero_add]
    exact one_ne_zero
  exact (add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (Real.smoothTransition.nonneg _)).ne'

def ratio (l m : R) (c : ℝ) : R := l*m * reciprocal (safe l c) (safe_nonzero l c)

theorem cut_ratio (l m : R) (c : ℝ) :
    l * ratio l m c * cut l c = m * cut l c := by
  apply eval_ext
  intro x
  rw [map_mul,map_mul,map_mul]
  by_cases h : eval x (cut l c) = 0
  · rw [h,mul_zero,mul_zero]
  have hs : eval x (safe l c) = eval x l * eval x l := by
    rw [safe,map_add,map_mul]
    change _ + Real.smoothTransition (eval x (1 - (2*c) • l)) = _
    rw [map_sub,map_one,map_smul,smul_eq_mul]
    rw [cut_eval] at h
    have he : 0 < 2*c*eval x l - 1 :=
      lt_of_not_ge fun hg => h (Real.smoothTransition.zero_of_nonpos hg)
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 1 - 2*c*eval x l ≤ 0),add_zero]
  have hx := safe_nonzero l c x
  rw [hs] at hx
  rw [ratio,map_mul,map_mul,reciprocal_eval,hs]
  have hl : eval x l ≠ 0 := left_ne_zero_of_mul hx
  field_simp
#print axioms cut_eval
#print axioms cut_sign
#print axioms safe_nonzero
#print axioms cut_ratio

end ADM.LapseShell.Phase
