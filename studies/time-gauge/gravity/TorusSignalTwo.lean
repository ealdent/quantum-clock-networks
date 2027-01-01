import TorusSignalTripleLimit
import TorusReadBalanced

/-! # Resolving the witness into just two candidate neutral transitions -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
open TorusRead (balanced balanced_unit)
variable (g : Fin 5) (j : Site)

theorem pair_orthogonal (h : Bool) :
    ⟪state g j h true,state g j h false⟫_ℂ = 0 := by
  have hn : slot g j h true ≠ slot g j h false := by
    intro he
    have h := congrArg Multiset.card he
    simp [slot,pairOcc] at h
    omega
  change ⟪basis AllMode (slot g j h true),basis AllMode (slot g j h false)⟫_ℂ = 0
  exact (basis AllMode).orthonormal.2 hn

def left (t : Bool) : neutral :=
  if t then balanced (state g j true true) (state g j true false) (-1)
  else state g j true true

def right (t : Bool) : neutral :=
  if t then balanced (state g j false true) (state g j false false) 1
  else state g j false false

theorem left_unit (t : Bool) : ‖left g j t‖ = 1 := by
  unfold left
  split
  · exact balanced_unit (state_unit _ _ _ _) (state_unit _ _ _ _) (pair_orthogonal _ _ _) (by simp)
  exact state_unit _ _ _ _

theorem right_unit (t : Bool) : ‖right g j t‖ = 1 := by
  unfold right
  split
  · exact balanced_unit (state_unit _ _ _ _) (state_unit _ _ _ _) (pair_orthogonal _ _ _) (by simp)
  exact state_unit _ _ _ _

theorem orthogonal (t : Bool) : ⟪left g j t,right g j t⟫_ℂ = 0 := by
  cases t <;> simp only [left,right,↓reduceIte,Bool.false_eq_true,balanced,
    inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,state_orthogonal,mul_zero,add_zero]

def realEntry (t : Bool) (A : Action) := (⟪left g j t,A (right g j t)⟫_ℂ).re

theorem difference (A : Action) :
    realEntry g j true A - realEntry g j false A = read g j A / 2 := by
  let x := (Real.sqrt 2)⁻¹
  have hx : x^2 = 1/2 := TorusRead.half_sq
  have hu : realEntry g j true A = x * (x * (score g j A true true + score g j A true false -
      (score g j A false true + score g j A false false))) := by
    simp only [realEntry,left,right,↓reduceIte,balanced,neg_one_smul,one_smul,
      map_smul,map_add,inner_smul_right,inner_smul_left,Complex.conj_ofReal,inner_add_left,
      inner_add_right,inner_neg_left,Complex.re_ofReal_mul,Complex.add_re,Complex.neg_re,
      score,x,sub_eq_add_neg]
    ring
  rw [hu,← mul_assoc,← pow_two,hx]
  change _ - score g j A true false = _
  unfold read
  ring

#print axioms difference
#print axioms orthogonal
end ADM.Quantum.AntiWick.Infinite.Signal
