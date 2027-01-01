import TorusSharpForceMatrix

/-! # Exact weak Heisenberg forces of the two unbounded neutral shear quadratures -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc neutral ket law matrix coeff)
open Osgood (Detector axis Line)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

variable {i : Fin 5} {a : ℂ} {A B : Detector}

/-- Infinitesimal phase-space displacement on the finite-particle core. -/
def displace (i : Fin 5) (a : ℂ) : NormalField.Op D :=
  a • raise i - conj a • lower i

private theorem displacement_entry (hd : SlotDeriv i a A B) (μ ν : Occ) :
    ⟪j (e μ),A.act (j (displace i a (e ν)))⟫_ℂ +
    ⟪j (displace i a (e μ)),A.act (j (e ν))⟫_ℂ =
    ⟪j (e μ),B.act (j (e ν))⟫_ℂ := by
  simp only [displace,LinearMap.sub_apply,LinearMap.smul_apply,raise_e,lower_e,map_sub,
    map_smul,j_e,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    conj_amp,starRingEnd_self_apply,Detector.act,AntiWick.Infinite.physical_matrix]
  rw [hd.matrix μ ν]
  ring

/-- Only the test vectors are acted on by the unbounded operator. Neither
the generator nor the derivative need preserve the finite-particle core. -/
theorem SlotDeriv.weak (hd : SlotDeriv i a A B) (x y : D) :
    ⟪j x,A.act (j (displace i a y))⟫_ℂ + ⟪j (displace i a x),A.act (j y)⟫_ℂ =
    ⟪j x,B.act (j y)⟫_ℂ := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add,inner_add_left,← hx,← hx']
    abel
  | single μ c =>
    rw [single_eq,map_smul,map_smul,map_smul,inner_smul_left,inner_smul_left,inner_smul_left,
      ← mul_add]
    congr 1
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' =>
      simp only [map_add,inner_add_right,← hy,← hy']
      abel
    | single ν d =>
      simp only [single_eq,map_smul,inner_smul_right,← mul_add,displacement_entry hd]

/-- [A,Qᵢ] = −i/2 Op(∂_{Im zᵢ} A) on finite neutral particles. -/
theorem weak_Q (hd : SlotDeriv i Complex.I A B) (x y : D) :
    ⟪j x,A.act (j (Q i y))⟫_ℂ - ⟪j (Q i x),A.act (j y)⟫_ℂ =
    (-Complex.I / 2) * ⟪j x,B.act (j y)⟫_ℂ := by
  rw [← hd.weak]
  simp only [Q,displace,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    map_smul,map_add,map_sub,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    inner_sub_left,inner_sub_right,Complex.conj_I,map_neg,map_div₀,map_one,map_ofNat]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- [A,Pᵢ] = ih Op(∂_{Re zᵢ} A) with the exact momentum normalization in Free.P. -/
theorem weak_P (hd : SlotDeriv i 1 A B) (h : ℝ) (x y : D) :
    ⟪j x,A.act (j (P h i y))⟫_ℂ - ⟪j (P h i x),A.act (j y)⟫_ℂ =
    Complex.I * (h : ℂ) * ⟪j x,B.act (j y)⟫_ℂ := by
  rw [← hd.weak]
  simp only [P,displace,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub,
    inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,map_mul,Complex.conj_I,
    map_neg,map_one,Complex.conj_ofReal]
  ring

#print axioms SlotDeriv.weak
#print axioms weak_Q
#print axioms weak_P
end ADM.Quantum.Sharp.Free
