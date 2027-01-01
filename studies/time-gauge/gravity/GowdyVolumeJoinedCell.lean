import GowdyVolumeJoinedPair

/-! # Exact splitting of the rewired quadratic and translation generators -/

noncomputable section
namespace ADM.Gowdy.VolumeJoined
open VolumeRotor VolumeTrial VolumeSeam VolumeJoin VolumeProp
open VolumeGraph (P C model)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

private theorem cell_lift {n l m : ℕ} [NeZero n] [NeZero l] [NeZero m]
    (r : ZMod n → ZMod l) (T : Space n m → Space l m)
    (A : ZMod l × Fin 7 → SiteOp l m) (B : ZMod n × Fin 7 → SiteOp n m)
    (ha : ∀ x y, T (x+y) = T x + T y)
    (hs : ∀ x y, T (x-y) = T x - T y)
    (hm : ∀ (a : ℝ) x, T (a • x) = a • T x)
    (hg : ∀ i k x, A (r i,k) (T x) = T (B (i,k) x)) (t : ℝ) (i j : ZMod n)
    (x : Space n m) : cell A t (r i) (r j) (T x) = T (cell B t i j x) := by
  simp only [cell,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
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

theorem cell_left (t : ℝ) (i j : ZMod N) (x : Space N m) (y : Space M m) :
    cell G t (e (.inl i)) (e (.inl j)) (tensor e x y) = tensor e (cell L t i j x) y :=
  cell_lift (fun i => e (.inl i)) (fun z => tensor e z y) G L
    (fun x z => by dsimp only; rw [map_add,ContinuousLinearMap.add_apply])
    (fun x z => by dsimp only; rw [map_sub,ContinuousLinearMap.sub_apply])
    (fun a x => by dsimp only; rw [← Complex.coe_smul,map_smul,ContinuousLinearMap.smul_apply,
      Complex.coe_smul])
    (fun i k z => generator_left e δ η hbar i k z y) t i j x

theorem cell_right (t : ℝ) (i j : ZMod M) (x : Space N m) (y : Space M m) :
    cell G t (e (.inr i)) (e (.inr j)) (tensor e x y) = tensor e x (cell R t i j y) :=
  cell_lift (fun i => e (.inr i)) (tensor e x) G R (map_add _) (map_sub _)
    (fun a z => by rw [← Complex.coe_smul,map_smul,Complex.coe_smul])
    (fun i k z => generator_right e δ η hbar i k x z) t i j y

theorem total_tensor (t : ℝ) (x : Space N m) (y : Space M m) :
    total G (next e) t (tensor e x y) =
      tensor e (((N:ℝ)⁻¹ • C B t) x) y + tensor e x (((M:ℝ)⁻¹ • C D t) y) := by
  rw [← total_next,← total_next,total,total,total]
  apply tensor_sum
  · intro i
    rw [next_left,cell_left]
  · intro i
    rw [next_right,cell_right]

private theorem momentum_sum (n : ℕ) [NeZero n] :
    P (lattice n m δ η hbar) = ∑ i, generators n m δ η hbar (i,2) := by
  rw [P,Finset.smul_sum]
  rfl

theorem P_tensor (x : Space N m) (y : Space M m) :
    P A (tensor e x y) = tensor e (P B x) y + tensor e x (P D y) := by
  rw [momentum_sum,momentum_sum,momentum_sum]
  exact tensor_sum e _ _ _ x y (fun i => generator_left e δ η hbar i 2 x y)
    (fun i => generator_right e δ η hbar i 2 x y)

theorem ham_tensor (t : ℝ) (x : Space N m) (y : Space M m) :
    (P A + total G (next e) t) (tensor e x y) =
      tensor e (ham (model B) (N:ℝ) t x) y + tensor e x (ham (model D) (M:ℝ) t y) := by
  rw [ContinuousLinearMap.add_apply,P_tensor,total_tensor]
  change _ = tensor e ((P B + (N:ℝ)⁻¹ • C B t) x) y +
    tensor e x ((P D + (M:ℝ)⁻¹ • C D t) y)
  simp only [ContinuousLinearMap.add_apply,map_add]
  abel

#print axioms cell_left
#print axioms cell_right
#print axioms total_tensor
#print axioms P_tensor
#print axioms ham_tensor

end ADM.Gowdy.VolumeJoined
