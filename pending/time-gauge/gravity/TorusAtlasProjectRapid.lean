import TorusAtlasProjectMoments

/-! # Rapid decrease of smooth readings from the actual ADM Hessian
The Hessian preserves smoothness on the algebra and has eigenvalue |p|²
on these modes after normalization. Every finite iterate is legitimate.
-/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Project
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open TensorForm (operator amplitude vector K K_ge_one K_pos)
open LatticeAtlas (loss loss_pos reciprocal_sum)

def Rapid (x : Data) : Prop := ∀ n : ℕ, Summable (fun i => K i ^ n * |x i|)

theorem gain (v : Fields J) (n : ℕ) :
    ∃ w : Fields J, ∀ i : Index, amplitude i w = K i ^ (2*n) * amplitude i v := by
  induction n with
  | zero => exact ⟨v,fun i => by simp⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨operator w, fun i => ?_⟩
    have h : amplitude i (operator w) = K i ^ 2 * amplitude i w := by
      rw [amplitude,← TensorForm.symmetric,TensorForm.eigen,map_smul,
        LinearMap.smul_apply,smul_eq_mul]
    rw [h,hw,Nat.mul_succ,pow_add]
    ring

theorem amplitude_bound (w : Fields J) (i : Index) :
    |amplitude i w| ≤ pairing w w + 1 := by
  have he : amplitude i w ^ 2 ≤ pairing w w := by
    simpa only [amplitude,Finset.sum_singleton] using
      TensorForm.bessel_fin TensorForm.basis w {i}
  nlinarith [sq_abs (amplitude i w),sq_nonneg (|amplitude i w|-1)]

theorem mode_rapid (v : Fields J) : Rapid (fun i => amplitude i v) := by
  intro n
  obtain ⟨w,hw⟩ := gain v (n+2)
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg (K_pos i).le _) (abs_nonneg _))
    (fun i => ?_) (reciprocal_sum.mul_right (pairing w w+1))
  have e := amplitude_bound w i
  rw [hw,abs_mul,abs_of_nonneg (pow_nonneg (K_pos i).le _)] at e
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (loss_pos i),loss,mul_right_comm,← pow_add]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (K_ge_one i) (show n+4 ≤ 2*(n+2) by omega)) (abs_nonneg _)).trans e

theorem readout_rapid (A : Tensor R) : Rapid (readout A) := by
  rw [show readout A = (fun i => amplitude i (packT A)) from funext (readout_eq A)]
  exact mode_rapid _

#print axioms mode_rapid
#print axioms readout_rapid
end ADM.Quantum.TorusAtlas.Project
