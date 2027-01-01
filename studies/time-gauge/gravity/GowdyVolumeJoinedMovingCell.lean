import GowdyVolumeJoinedPair
import GowdyVolumeSeamMovingBase

/-! # Exact splitting of the rewired moving-coordinate wave generator -/

noncomputable section
namespace ADM.Gowdy.VolumeJoined
open VolumeRotor VolumeTrial VolumeSeam VolumeJoin VolumeProp
open VolumeGraph (P C model)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

private theorem movingCell_lift {n l m : ℕ} [NeZero n] [NeZero l] [NeZero m]
    (r : ZMod n → ZMod l) (T : Space n m → Space l m)
    (A : ZMod l × Fin 7 → SiteOp l m) (B : ZMod n × Fin 7 → SiteOp n m)
    (ha : ∀ x y, T (x+y) = T x + T y)
    (hs : ∀ x y, T (x-y) = T x - T y)
    (hm : ∀ (a : ℝ) x, T (a • x) = a • T x)
    (hg : ∀ i k x, A (r i,k) (T x) = T (B (i,k) x)) (t : ℝ) (i j : ZMod n)
    (x : Space n m) : movingCell A t (r i) (r j) (T x) = T (movingCell B t i j x) := by
  simp only [movingCell,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,hg,ha,hs,hm,map_sub]

variable {N M m : ℕ} [NeZero N] [NeZero M] [NeZero m]
  (e : (ZMod N ⊕ ZMod M) ≃ ZMod (N+M))
  (δ η hbar : ℝ)
local notation "A" => lattice (N+M) m δ η hbar
local notation "B" => lattice N m δ η hbar
local notation "D" => lattice M m δ η hbar
local notation "G" => generators (N+M) m δ η hbar
local notation "L" => generators N m δ η hbar
local notation "R" => generators M m δ η hbar

theorem movingCell_left (t : ℝ) (i j : ZMod N) (x : Space N m) (y : Space M m) :
    movingCell G t (e (.inl i)) (e (.inl j)) (tensor e x y) = tensor e (movingCell L t i j x) y :=
  movingCell_lift (fun i => e (.inl i)) (fun z => tensor e z y) G L
    (fun x z => by dsimp only; rw [map_add,ContinuousLinearMap.add_apply])
    (fun x z => by dsimp only; rw [map_sub,ContinuousLinearMap.sub_apply])
    (fun a x => by dsimp only; rw [← Complex.coe_smul,map_smul,ContinuousLinearMap.smul_apply,
      Complex.coe_smul])
    (fun i k z => generator_left e δ η hbar i k z y) t i j x

theorem movingCell_right (t : ℝ) (i j : ZMod M) (x : Space N m) (y : Space M m) :
    movingCell G t (e (.inr i)) (e (.inr j)) (tensor e x y) = tensor e x (movingCell R t i j y) :=
  movingCell_lift (fun i => e (.inr i)) (tensor e x) G R (map_add _) (map_sub _)
    (fun a z => by rw [← Complex.coe_smul,map_smul,Complex.coe_smul])
    (fun i k z => generator_right e δ η hbar i k x z) t i j y

theorem movingTotal_tensor (t : ℝ) (x : Space N m) (y : Space M m) :
    movingTotal G (next e) t (tensor e x y) =
      tensor e (((N:ℝ)⁻¹ • VolumeMoving.C B t) x) y + tensor e x (((M:ℝ)⁻¹ • VolumeMoving.C D t) y) := by
  rw [← movingTotal_next,← movingTotal_next,movingTotal,movingTotal,movingTotal]
  apply tensor_sum
  · intro i
    rw [next_left,movingCell_left]
  · intro i
    rw [next_right,movingCell_right]

#print axioms movingCell_left
#print axioms movingCell_right
#print axioms movingTotal_tensor

end ADM.Gowdy.VolumeJoined
