import SliceFluxNormalJet
import SliceFluxNormalMetric

/-! # Proper lapses reproduce the induced-inverse shift, including label transport -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}


theorem adv_mul (X : Vec R) (f g : R) :
    adv X (f*g) = f * adv X g + g * adv X f := by
  simp only [adv,Derivation.leibniz,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem vertical_symm (T W W' M N : R) :
    db T W W' M N = db T W W' N M := by
  simp only [db,dVertical,b,adv_mul,adv_v]
  ring

theorem vertical (_h : Spacelike T) (W W' M N : R) :
    db T W W' M N - db T W W' N M = 0 :=
  sub_eq_zero.mpr (vertical_symm T W W' M N)

/-- The covector with the order fixed by M acting first on the motion N. -/
def covector (M N : R) : Vec R := fun i => N * chart.d i M - M * chart.d i N

theorem contraction_covector (X : Vec R) (M N : R) :
    contraction X (covector M N) = N * adv X M - M * adv X N := by
  simp only [contraction,covector,adv,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem material (T W W' M N : R) (i : I) :
    dv T W W' M N i + adv (v T W M) (v T W N i) =
      dTemporal T W W' M * N * normal T i +
        temporal T W * N * chart.d i (b T W M) +
        temporal T W * M * adv (normal T) (temporal T W * normal T i) * N := by
  have he : v T W N i = (temporal T W * normal T i) * N := by rw [v]; ring
  rw [dv,he,adv_mul,adv_v,adv_v]
  ring

theorem material_sub (T W W' M N : R) (i : I) :
    dv T W W' M N i - dv T W W' N M i +
      adv (v T W M) (v T W N i) - adv (v T W N) (v T W M i) =
      verticalFactor T W * temporal T W * (covector M N i + invRoot T^2 * normal T i *
        contraction (normal T) (covector M N)) := by
  rw [sub_add_eq_add_sub,sub_sub,material,material,contraction_covector]
  simp only [dTemporal,b,adv_mul,Derivation.leibniz,smul_eq_mul,covector,temporal]
  ring

theorem factors (h : Spacelike T) (W : R) : verticalFactor T W * temporal T W = W^2 := by
  calc
    _ = W^2 * (root T * invRoot T) := by rw [verticalFactor,temporal]; ring
    _ = _ := by rw [cancel h,mul_one]

/-- The only surviving term is tangential, with precisely the inverse of
the pullback metric. No spatial constancy of W or W' was used. -/
theorem spatial (h : Spacelike T) (W W' M N : R) (i : I) :
    dv T W W' M N i - dv T W W' N M i +
      adv (v T W M) (v T W N i) - adv (v T W N) (v T W M i) =
      ∑ j, up T W i j * (N * chart.d j M - M * chart.d j N) := by
  rw [material_sub,factors h]
  exact (up_contract T W i (covector M N)).symm

#print axioms vertical
#print axioms material_sub
#print axioms spatial
end ADM.Slice.GraphFlux.ProperNormal
