import SliceFluxNormalBase

/-! # Mark velocity, future unit normal and the actual inverse induced metric -/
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


variable {A W : R}

def contraction (X Y : Vec R) := ∑ i, X i * Y i

/-- Ambient conformal metric with scale factor A. -/
def ambient (A : R) (Z Y : R × Vec R) := A^2 * (contraction Z.2 Y.2 - Z.1 * Y.1)

def tangent (T : R) (X : Vec R) : R × Vec R := (adv X T,X)

def marked (T W N : R) : R × Vec R := (b T W N + adv (v T W N) T, v T W N)

theorem adv_v (T W N f : R) :
    adv (v T W N) f = temporal T W * N * adv (normal T) f := by
  simp only [adv,v,Finset.mul_sum,mul_assoc]

theorem adv_self (T : R) : adv (normal T) T = mag (normal T) := by
  simp only [adv,normal,mag,sq]

theorem vertical_eq (h : Spacelike T) (W : R) :
    verticalFactor T W = temporal T W * gap T := by
  rw [verticalFactor,temporal,← root_sq h]
  calc
    _ = W * root T * (root T * invRoot T) := by rw [cancel h,mul_one]
    _ = _ := by ring

theorem marked_time (h : Spacelike T) (W N : R) :
    (marked T W N).1 = temporal T W * N := by
  change b T W N + adv (v T W N) T = _
  rw [b,adv_v,adv_self,vertical_eq h,gap]
  ring

theorem marked_future (h : Spacelike T) (hw : ∀ x, 0 < eval x W) (x : Point) :
    0 < eval x (marked T W 1).1 := by
  rw [marked_time h,mul_one,temporal,map_mul]
  exact mul_pos (hw x) (invRoot_pos h x)

theorem marked_orthogonal (h : Spacelike T) (A W N : R) (X : Vec R) :
    ambient A (marked T W N) (tangent T X) = 0 := by
  have hd : contraction (v T W N) X = temporal T W * N * adv X T := by
    rw [contraction,adv,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [v,normal]
    ring
  rw [ambient,marked_time h]
  change A^2 * (contraction (v T W N) X - temporal T W * N * adv X T) = 0
  rw [hd,sub_self,mul_zero]

theorem marked_norm (h : Spacelike T) (hw : A*W=1) (M N : R) :
    ambient A (marked T W M) (marked T W N) = -(M*N) := by
  have hd : contraction (v T W M) (v T W N) = temporal T W ^ 2 * M * N * mag (normal T) := by
    rw [contraction,mag,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [v,v]
    ring
  rw [ambient,marked_time h,marked_time h]
  change A^2 * (contraction (v T W M) (v T W N) - _) = _
  rw [hd,temporal]
  calc
    _ = -((A*W)^2 * (gap T * invRoot T^2) * (M*N)) := by rw [gap]; ring
    _ = _ := by rw [hw,cancel_sq h,one_pow,one_mul,one_mul]

theorem marked_unit (h : Spacelike T) (hw : A*W=1) :
    ambient A (marked T W 1) (marked T W 1) = -1 := by
  simpa only [one_mul] using marked_norm h hw 1 1

theorem induced (T A : R) (i j : I) :
    ambient A (tangent T (axisR i)) (tangent T (axisR j)) = down T A i j := by
  simp [ambient,tangent,contraction,adv,axisR,down,normal]

theorem up_contract (T W : R) (i : I) (f : Vec R) :
    ∑ j, up T W i j * f j =
      W^2 * (f i + invRoot T^2 * normal T i * contraction (normal T) f) := by
  have he (j : I) : up T W i j * f j = W^2 * ((if i=j then f j else 0) +
      invRoot T^2 * normal T i * (normal T j * f j)) := by
    rw [up]
    split <;> ring
  simp only [he,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,contraction]

theorem inverse (h : Spacelike T) (hw : A*W=1) (i j : I) :
    ∑ k, up T W i k * down T A k j = if i=j then 1 else 0 := by
  have hd : contraction (normal T) (fun k => down T A k j) =
      A^2 * normal T j * gap T := by
    have he (k : I) : normal T k * down T A k j =
        (if k=j then A^2 * normal T k else 0) -
          A^2 * normal T j * (normal T k)^2 := by
      rw [down]
      split <;> ring
    simp only [contraction,he,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,gap,mag]
    ring
  rw [up_contract T W i (fun k => down T A k j),hd,down]
  calc
    _ = (A*W)^2 * ((if i=j then 1 else 0) +
      (gap T * invRoot T^2 - 1) * normal T i * normal T j) := by ring
    _ = _ := by rw [hw,cancel_sq h]; ring

#print axioms marked_time
#print axioms marked_orthogonal
#print axioms marked_unit
#print axioms induced
#print axioms inverse
end ADM.Slice.GraphFlux.ProperNormal
