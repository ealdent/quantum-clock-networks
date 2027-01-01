import GowdyVolumeJoinInner
import GowdyVolumeJoinLocal

/-! # Action of each local generator on the joined state -/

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
  (δ η hbar : ℝ)

theorem generator_left (i : ZMod N) (k : Fin 7) (x : Space N m) (y : Space M m) :
    generators (N+M) m δ η hbar (e (.inl i),k) (tensor e x y) =
      tensor e (generators N m δ η hbar (i,k) x) y := by
  ext c
  rw [tensor_apply]
  apply generator_local
  · rfl
  intro u
  rw [tensor_apply]
  congr 2 <;> funext j <;> simp [kick_apply]

theorem generator_right (i : ZMod M) (k : Fin 7) (x : Space N m) (y : Space M m) :
    generators (N+M) m δ η hbar (e (.inr i),k) (tensor e x y) =
      tensor e x (generators M m δ η hbar (i,k) y) := by
  ext c
  rw [tensor_apply,mul_comm]
  apply generator_local
  · rfl
  intro u
  rw [tensor_apply,mul_comm]
  congr 2 <;> funext j <;> simp [kick_apply]

#print axioms generator_left
#print axioms generator_right

end ADM.Gowdy.VolumeJoin
