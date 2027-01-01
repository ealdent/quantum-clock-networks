import SliceFluxSmoothInverse
import SliceFluxProper

/-! # Proper-normal motions of a marked conformal-time graph -/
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


/-- The squared spacelike margin. -/
def gap (T : R) : R := 1 - mag (normal T)

theorem gap_pos (h : Spacelike T) (x : Point) : 0 < eval x (gap T) := by
  rw [gap,map_sub,map_one]
  exact sub_pos.mpr (h x)

open Classical in
/-- Smooth positive square root on spacelike graphs. Only germs there matter. -/
def root (T : R) : R :=
  if h : Spacelike T then
    ⟨fun x => Real.sqrt (eval x (gap T)),
     (smooth (gap T)).sqrt (fun x => (gap_pos h x).ne'),
     fun i x => congrArg Real.sqrt (periodic (gap T) i x)⟩
  else 0

theorem root_eval (h : Spacelike T) (x : Point) :
    eval x (root T) = Real.sqrt (eval x (gap T)) := by rw [root,dif_pos h]; rfl

theorem root_pos (h : Spacelike T) (x : Point) : 0 < eval x (root T) := by
  rw [root_eval h]
  exact Real.sqrt_pos.mpr (gap_pos h x)

theorem root_sq (h : Spacelike T) : root T ^ 2 = gap T := by
  apply eval_ext
  intro x
  rw [map_pow,root_eval h,Real.sq_sqrt (gap_pos h x).le]

open Classical in
def invRoot (T : R) : R :=
  if h : Spacelike T then reciprocal (root T) (fun x => (root_pos h x).ne') else 0

theorem invRoot_eval (h : Spacelike T) (x : Point) :
    eval x (invRoot T) = (eval x (root T))⁻¹ := by
  rw [invRoot,dif_pos h,reciprocal_eval]

theorem invRoot_pos (h : Spacelike T) (x : Point) : 0 < eval x (invRoot T) := by
  rw [invRoot_eval h]
  exact inv_pos.mpr (root_pos h x)

theorem cancel (h : Spacelike T) : root T * invRoot T = 1 := by
  rw [invRoot,dif_pos h,mul_reciprocal]

theorem cancel_sq (h : Spacelike T) : gap T * invRoot T ^ 2 = 1 := by
  rw [← root_sq h,← mul_pow,cancel h,one_pow]

theorem invRoot_sq (h : Spacelike T) : invRoot T ^ 2 = margin h := by
  calc
    _ = (gap T * margin h) * invRoot T ^ 2 := by rw [gap,margin_exact h,one_mul]
    _ = (gap T * invRoot T ^ 2) * margin h := by ring
    _ = _ := by rw [cancel_sq h,one_mul]

/-- Spatial transport of a scalar in the current graph coordinates. -/
def adv (X : Vec R) (f : R) : R := ∑ i, X i * chart.d i f

/-- Vertical graph height at a fixed spatial coordinate per unit lapse. -/
def verticalFactor (T W : R) := W * root T

/-- Conformal time component of the future unit normal for W = 1/a > 0. -/
def temporal (T W : R) := W * invRoot T

/-- Graph velocity at fixed position and proper lapse N. -/
def b (T W N : R) := verticalFactor T W * N

/-- Spatial velocity of the mark carried along the normal. -/
def v (T W N : R) : Vec R := fun i => temporal T W * N * normal T i

def up (T W : R) : Tensor R := fun i j =>
  W^2 * ((if i=j then 1 else 0) + invRoot T^2 * normal T i * normal T j)

def down (T A : R) : Tensor R := fun i j =>
  A^2 * ((if i=j then 1 else 0) - normal T i * normal T j)

#print axioms root_sq
#print axioms cancel
#print axioms invRoot_sq
end ADM.Slice.GraphFlux.ProperNormal
