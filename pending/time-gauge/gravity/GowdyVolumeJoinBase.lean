import GowdyVolumeSeamBase
import GowdyVolumeTrial

/-! # Tensor map for joining two disjoint cyclic lattices

No adjacency assumption is made on the identification of sites.
The target is the full configuration space before cyclic projection. -/

noncomputable section
namespace ADM.Gowdy.VolumeJoin
open VolumeRotor VolumeTrial VolumeSeam
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {N M m : ℕ} [NeZero N] [NeZero M] [NeZero m]
  (e : (ZMod N ⊕ ZMod M) ≃ ZMod (N+M))

def splitConfig : Config (N+M) m ≃ Config N m × Config M m where
  toFun c := (fun i => c (e (.inl i)), fun j => c (e (.inr j)))
  invFun p := fun k => Sum.elim p.1 p.2 (e.symm k)
  left_inv c := by
    funext k
    obtain ⟨i,rfl⟩ := e.surjective k
    cases i <;> simp
  right_inv p := by
    apply Prod.ext <;> funext k <;> simp

private def right (x : Space N m) : Space M m →ₗ[ℂ] Space (N+M) m where
  toFun y := WithLp.toLp 2 fun c => x (splitConfig e c).1 * y (splitConfig e c).2
  map_add' y z := by ext c; simp [mul_add]
  map_smul' q y := by ext c; simp [mul_left_comm]

private def left : Space N m →ₗ[ℂ] Space M m →L[ℂ] Space (N+M) m where
  toFun x := (right e x).toContinuousLinearMap
  map_add' x z := by
    ext y c
    exact add_mul (x (splitConfig e c).1) (z (splitConfig e c).1) (y (splitConfig e c).2)
  map_smul' q x := by
    ext y c
    exact mul_assoc q (x (splitConfig e c).1) (y (splitConfig e c).2)

def tensor : Space N m →L[ℂ] Space M m →L[ℂ] Space (N+M) m :=
  (left e).toContinuousLinearMap

theorem tensor_apply (x : Space N m) (y : Space M m) (c : Config (N+M) m) :
    tensor e x y c = x (fun i => c (e (.inl i))) * y (fun j => c (e (.inr j))) :=
  rfl

#print axioms splitConfig
#print axioms tensor
#print axioms tensor_apply

end ADM.Gowdy.VolumeJoin
