import TensorFormRays

/-! # A fourth-power Bessel estimate from the actual ADM Hessian -/
noncomputable section
namespace ADM.Quantum.TensorForm
open TorusSpace Wheeler LatticeTT HJ.Sample Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

open Finset

def operator : Module.End ℝ (Fields J) :=
  (2:ℝ) • region.hess (flat 0) (HJ.U 1)

def control (h : Fields J) := pairing (operator h) (operator h)

theorem control_nonneg (h : Fields J) : 0 ≤ control h := pair_nonneg _

theorem symmetric (v w : Fields J) : pairing (operator v) w = pairing v (operator w) := by
  rw [pair_symm v,operator,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,
    map_smul,LinearMap.smul_apply,LinearMap.smul_apply,region.symmetric]

variable {ι : Type} {e : ι → Fields J}

def Orthonormal (e : ι → Fields J) : Prop :=
  (∀ i, pairing (e i) (e i) = 1) ∧ (∀ ⦃i j : ι⦄, i ≠ j → pairing (e i) (e j) = 0)

theorem bessel_fin (he : Orthonormal e) (w : Fields J) (s : Finset ι) :
    (∑ i ∈ s, (pairing (e i) w)^2) ≤ pairing w w := by
  classical
  let p : Fields J := ∑ i ∈ s, (pairing (e i) w) • e i
  have h (i j : ι) : pairing (e i) (e j) = if i = j then 1 else 0 := by
    split
    · subst j; exact he.1 _
    · exact he.2 ‹_›
  have hm (i : ι) (hi : i ∈ s) : pairing (e i) p = pairing (e i) w := by
    simp [p,map_sum,map_smul,smul_eq_mul,h,hi]
  have hw : pairing p w = ∑ i ∈ s, pairing (e i) w ^ 2 := by
    simp [p,map_sum,map_smul,LinearMap.sum_apply,pow_two]
  have hh : pairing p p = pairing p w := by
    conv_lhs => lhs; arg 1; unfold p
    rw [map_sum,hw]
    refine sum_congr rfl fun i hi => ?_
    rw [map_smul,smul_eq_mul,pair_symm p,hm i hi,pow_two]
  have hp := pair_nonneg (w-p)
  rw [map_sub,map_sub pairing,LinearMap.sub_apply,LinearMap.sub_apply,pair_symm w p,hh,hw] at hp
  linarith

theorem weighted_fin {v : Index → Fields J} (h : Orthonormal v)
    (eig : ∀ i, operator (v i) = K i ^ 2 • v i) (w : Fields J) (s : Finset Index) :
    (∑ i ∈ s, K i ^ 4 * pairing (v i) w ^ 2) ≤ control w := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (bessel_fin h (operator w) s)
  intro i _
  rw [← symmetric,eig,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

#print axioms symmetric
#print axioms bessel_fin
#print axioms weighted_fin

end ADM.Quantum.TensorForm
