import SplitTransportBase
import SplitPointDDBase
import SplitAllKernelBase
import SplitRepeatShift

/-! The spatial shift along axis zero as a scalar lattice stencil. -/
noncomputable section
namespace ADM.Split.KernelMove
open SplitLimit TorusSpace Finset SplitADM
open EvenNode (directed)
open Repeat (Raw Cell e0)
open Transport (Stencil generator)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {ι : Type} {n : ℕ}

def D0 (n : ℕ) : Stencil n := gridDiff n 0 r1

def T (n : ℕ) (o : Near) : Stencil n := SplitLimit.shift n (o.steps n)

def L (n : ℕ) (S : Finset ι) (w : ι → ℝ) (o : ι → Near) : Stencil n :=
  ∑ i ∈ S, w i • (T n (o i)).comp (D0 n)

def B (n : ℕ) (S : Finset ι) (w : ι → ℝ) (o : ι → Near) : Stencil n :=
  -(∑ i ∈ S, w i • (D0 n).comp (T n (o i).back))

theorem D0_one (n : ℕ) : D0 n 1 = 0 := by
  funext x
  change (2 * r1.h n)⁻¹ * ((1:ℝ) - 1) = 0
  rw [sub_self, mul_zero]

theorem T_one (n : ℕ) (o : Near) : T n o 1 = 1 := rfl

theorem L_apply (S : Finset ι) (w : ι → ℝ) (o : ι → Near) (f : Cell n → ℝ) :
    L n S w o f = ∑ i ∈ S, w i • T n (o i) (D0 n f) := by
  simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

theorem B_apply (S : Finset ι) (w : ι → ℝ) (o : ι → Near) (f : Cell n → ℝ) :
    B n S w o f = -(∑ i ∈ S, w i • D0 n (T n (o i).back f)) := by
  simp only [B, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]

theorem L_one (n : ℕ) (S : Finset ι) (w : ι → ℝ) (o : ι → Near) :
    L n S w o 1 = 0 := by
  simp only [L_apply, D0_one, map_zero, smul_zero, sum_const_zero]

theorem B_one (n : ℕ) (S : Finset ι) (w : ι → ℝ) (o : ι → Near) :
    B n S w o 1 = 0 := by
  simp only [B_apply, T_one, D0_one, smul_zero, sum_const_zero, neg_zero]

theorem local_adjoint (n : ℕ) (f g : Cell n → ℝ) :
    mean n (f * D0 n g) = mean n ((-D0 n) f * g) := by
  rw [D0, mean_gridDiff, LinearMap.neg_apply, neg_mul, map_neg]

theorem directed_adjoint (n : ℕ) (o : Near) (f g : Cell n → ℝ) :
    mean n (f * T n o (D0 n g)) = -mean n (D0 n (T n o.back f) * g) := by
  rw [T, D0, mean_shift, mean_gridDiff]
  rfl

theorem adjoint (n : ℕ) (S : Finset ι) (w : ι → ℝ) (o : ι → Near) (f g : Cell n → ℝ) :
    mean n (f * L n S w o g) = mean n (B n S w o f * g) := by
  simp only [L_apply, B_apply, neg_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, map_sum, map_neg, map_smul, directed_adjoint, smul_neg, sum_neg_distrib]

#print axioms D0
#print axioms T
#print axioms L
#print axioms B
#print axioms D0_one
#print axioms T_one
#print axioms L_apply
#print axioms B_apply
#print axioms L_one
#print axioms B_one
#print axioms local_adjoint
#print axioms directed_adjoint
#print axioms adjoint

end ADM.Split.KernelMove
