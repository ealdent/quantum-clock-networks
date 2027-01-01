import SplitMixedRigid
import SplitKernelMove
import SplitCrossQuantum

/-! # A mixed defect on the same solution that detects every placement -/
noncomputable section
namespace ADM.Split.MixTest
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat Transport
open Dispersion (Axial)
open AxialData
variable {n : ℕ} {L B : Stencil n} {a : Cell n → ℝ}

open KernelMove (D0)
open PointDD (localShift)
open CrossTest (slice layer)
open AxialLie (axisUnit)

theorem point_dual (n : ℕ) : Dual (D0 n) (-D0 n) :=
  ⟨KernelMove.D0_one n,KernelMove.local_adjoint n, by
    rw [LinearMap.neg_apply,KernelMove.D0_one,neg_zero]⟩

theorem spike_sq (n : ℕ) : CrossTest.spike n * CrossTest.spike n = (1/4:ℝ) • (1 : Cell n → ℝ) := by
  funext x
  simp only [Pi.mul_apply,CrossTest.spike,layer,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
  split <;> norm_num

theorem active (hn : 20 ≤ n) : D0 n (CrossTest.spike n) ≠ 0 := by
  have h : ((2:ℕ) : ZMod (n+1)) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  intro he
  have hp := (AxialLie.diff_zero_iff _).mp he 0
  have ht : ((2:ℕ) • axisUnit n) 0 ≠ 0 := by
    simpa [axisUnit,rot,arm,r1,Radius.fixed,nsmul_eq_mul] using h
  simp only [zero_add,CrossTest.spike,layer,ht,if_false,Pi.zero_apply,if_true] at hp
  norm_num at hp

theorem spike_defect (hn : 20 ≤ n) : defect (-D0 n) (CrossTest.spike n) ≠ 0 := by
  intro he
  rw [defect,spike_sq,map_smul,(point_dual n).conserve,smul_zero,sub_zero] at he
  apply active hn
  funext x
  have h := congrFun he x
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,LinearMap.neg_apply,Pi.neg_apply,
    Pi.zero_apply] at h ⊢
  have hne : CrossTest.spike n x ≠ 0 := by unfold CrossTest.spike layer; split <;> norm_num
  exact neg_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)).resolve_left hne)

#print axioms point_dual
#print axioms spike_sq
#print axioms active
#print axioms spike_defect

end ADM.Split.MixTest
