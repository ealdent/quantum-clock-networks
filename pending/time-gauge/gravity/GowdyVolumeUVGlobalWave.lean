import GowdyVolumeUVGlobalTower
import GowdyVolumePhaseBase

/-! # All-time packet velocities with signed affine drift -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}


theorem affine_deriv (s A k b : ℝ) :
    HasDerivAt (fun t : ℝ => phase (k*(s*t-s*A)))
      (phase (k*(s*b-s*A)) * ((k:ℂ) * s * Complex.I)) b := by
  simpa only [mul_one,Complex.ofReal_mul] using VolumeSubtract.phase_deriv
    ((((hasDerivAt_id' b).const_mul s).sub_const (s*A)).const_mul k)

theorem phase_wave_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k s A b c : ℝ) (x y : E) :
    ‖phase (k*(s*b-s*A)) • x - phase (k*(s*c-s*A)) • y‖ ≤
      ‖x-y‖ + |k| * |s| * |b-c| * ‖y‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (phase (k*(s*b-s*A)) • y) _).trans ?_
  rw [← smul_sub,← sub_smul,norm_smul,norm_smul,phase_norm,one_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (VolumePhase.phase_lipschitz _ _).trans_eq ?_
  rw [show k*(s*b-s*A) - k*(s*c-s*A) = k*s*(b-c) by ring,abs_mul,abs_mul]

theorem wave_uniform (s A : ℝ) (hf : ∀ n, ∃ z, f.val n = ray z) (L U : ℝ) :
    ∀ᵐ k : ℝ, ∃ C : ℝ, ∀ b ∈ Icc L U, ∀ c ∈ Icc L U,
      ‖wave s A (Product.ket f) b k - wave s A (Product.ket f) c k‖ ≤ C * |b-c| := by
  have hne : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with k hk
  obtain ⟨C,_,hC⟩ := tower_uniform hk A L U hf
  refine ⟨C+|k| * |s| * ‖Product.ket f‖,fun b hb c hc => ?_⟩
  unfold wave
  refine (phase_wave_le ..).trans ?_
  rw [LinearIsometryEquiv.norm_map,add_mul,mul_right_comm (|k| * |s|) |b-c|]
  exact add_le_add (hC b hb c hc) le_rfl

def velocity (s k A b : ℝ) (f : Word ground) (N : ℕ) :=
  (phase (k*(s*b-s*A)) * ((k:ℂ)*s*Complex.I)) • smoothTower k A b (Product.ket f) +
  phase (k*(s*b-s*A)) • ∑ n ∈ Finset.range N, inserted k A b f n

theorem wave_velocity (s A b : ℝ) (hk : k ≠ 0) (hf : ∀ n, ∃ z, f.val n = ray z) :
    ∃ y : Radiation, Tendsto (velocity s k A b f) atTop (𝓝 y) ∧
      HasDerivAt (fun t => wave s A (Product.ket f) t k) y b := by
  obtain ⟨y,hy,hd⟩ := tower_strong hk A b hf
  exact ⟨_, tendsto_const_nhds.add (tendsto_const_nhds.smul hy), ((affine_deriv s A k b).smul hd).congr_deriv (add_comm _ _)⟩

theorem wave_all (s A : ℝ) (hf : ∀ n, ∃ z, f.val n = ray z) (b : ℝ) :
    ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun t => wave s A (Product.ket f) t k) b := by
  have hne : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with k hk
  exact (affine_phase s A k b).smul (tower_diff hk A hf b)

#print axioms affine_deriv
#print axioms phase_wave_le
#print axioms wave_uniform
#print axioms velocity
#print axioms wave_velocity
#print axioms wave_all

end ADM.Gowdy.VolumeUV
