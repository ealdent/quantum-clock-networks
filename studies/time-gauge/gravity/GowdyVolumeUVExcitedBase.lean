import GowdyVolumeUVSum

/-! # Free occupation phases for one harmonic

A free rotation by t multiplies the jth coefficient by exp(i j t).
For the log-area transit the rotation angle is the negative of the
integrated frequency. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open Weyl (phase)
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

def transit (a b : ℝ) (n : ℕ) : ℝ := 8*Real.pi*((n:ℝ)+1)*(Real.exp b - Real.exp a)

theorem turn_transit (k a b : ℝ) (n : ℕ) :
    turn (omega k n) a b = phase (-(transit a b n / k)) := by
  rw [turn,omega,transit]
  congr 1
  ring

private def rotate (t : ℝ) (x : Oscillator) : Oscillator :=
  ⟨fun j => phase t ^ j * x j,by
    apply memℓp_gen
    simpa only [norm_mul,norm_pow,Weyl.phase_norm,one_pow,one_mul] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp x)⟩

private theorem rotate_apply (t : ℝ) (x : Oscillator) (j : ℕ) :
    rotate t x j = phase t ^ j * x j := rfl

private theorem rotate_add (t s : ℝ) (x : Oscillator) :
    rotate t (rotate s x) = rotate (t+s) x := by
  refine lp.ext <| funext fun j => ?_
  rw [rotate_apply,rotate_apply,rotate_apply,Weyl.phase_add,mul_pow,mul_assoc]

private theorem rotate_zero (x : Oscillator) : rotate 0 x = x := by
  refine lp.ext <| funext fun j => ?_
  rw [rotate_apply,Weyl.phase_zero,one_pow,one_mul]

def freeOp (t : ℝ) : Product.Op Oscillator where
  toFun := rotate t
  invFun := rotate (-t)
  left_inv x := by rw [rotate_add,neg_add_cancel,rotate_zero]
  right_inv x := by rw [rotate_add,add_neg_cancel,rotate_zero]
  map_add' x y := by
    refine lp.ext <| funext fun j => ?_
    simp only [lp.coeFn_add,Pi.add_apply,rotate_apply,mul_add]
  map_smul' r x := by
    refine lp.ext <| funext fun j => ?_
    simp only [lp.coeFn_smul,Pi.smul_apply,rotate_apply,smul_eq_mul,RingHom.id_apply]
    ring
  norm_map' x := by
    change ‖rotate t x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [oscillator_norm_sq,oscillator_norm_sq]
    simp only [rotate_apply,norm_mul,norm_pow,Weyl.phase_norm,one_pow,one_mul]

theorem freeOp_apply (t : ℝ) (x : Oscillator) (j : ℕ) :
    freeOp t x j = phase t ^ j * x j := rfl

theorem freeOp_adj (t : ℝ) : (freeOp t).symm = freeOp (-t) :=
  LinearIsometryEquiv.ext (fun _ => rfl)

theorem freeOp_ket (t : ℝ) (j : ℕ) : freeOp t (ket j) = phase t ^ j • ket j := by
  refine lp.ext <| funext fun i => ?_
  rw [freeOp_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_apply]
  by_cases h : i = j
  · rw [h]
  · rw [if_neg h,mul_zero,mul_zero]

theorem freeOp_ray (t : ℝ) (z : Labels) :
    freeOp t (ray z) = squeezed z.val.1 (phase t * z.val.2) := by
  have hd : ‖z.val.1‖^2 - ‖phase t * z.val.2‖^2 = 1 := by
    rw [norm_mul,Weyl.phase_norm,one_mul]
    exact z.property
  refine lp.ext <| funext fun j => ?_
  rw [freeOp_apply,ray_apply,squeezed_apply hd,mul_div_assoc,mul_pow,mul_left_comm]

theorem freeOp_joint :
    Continuous (fun p : ℝ × Oscillator => freeOp p.1 p.2) := by
  apply ray_joint
  intro z
  simp only [freeOp_ray]
  apply continuous_squeezed continuous_const (Weyl.phase_cont.mul continuous_const)
  intro t
  rw [norm_mul,Weyl.phase_norm,one_mul]
  exact z.property

#print axioms transit
#print axioms turn_transit
#print axioms freeOp
#print axioms freeOp_apply
#print axioms freeOp_adj
#print axioms freeOp_ket
#print axioms freeOp_ray
#print axioms freeOp_joint

end ADM.Gowdy.VolumeUV
