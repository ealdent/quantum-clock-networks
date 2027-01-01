import SliceWaveSharpLocal

/-! # Second quantization of a phase, including continuity and field covariance -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick (Fock basis basis_left)
namespace Particles

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

def rotated (φ : Occ → ℝ) (x : H) (μ : Occ) : ℂ := phase (φ μ) * x μ

theorem rot_sum (φ : Occ → ℝ) (x : H) :
    HasSum (fun μ => ‖rotated φ x μ‖^2) (‖x‖^2) := by
  simp only [rotated,norm_mul,phase_norm,one_mul]
  exact mass_sum _

def rot (φ : Occ → ℝ) : H →ₗᵢ[ℂ] H where
  toFun x := ⟨rotated φ x,memℓp_gen (by simpa using (rot_sum φ x).summable)⟩
  map_add' x y := lp.ext (funext fun μ => show rotated φ (x+y) μ =
    rotated φ x μ + rotated φ y μ by simp only [rotated,lp.coeFn_add,Pi.add_apply,mul_add])
  map_smul' c x := lp.ext (funext fun μ => show rotated φ (c • x) μ = c * rotated φ x μ by
    simp only [rotated,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm])
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((mass_sum _).unique (rot_sum φ x))

theorem rot_apply (φ : Occ → ℝ) (x : H) (μ : Occ) : rot φ x μ = phase (φ μ) * x μ := rfl

theorem rot_zero (x : H) : rot 0 x = x := by
  apply lp.ext
  funext μ
  rw [rot_apply,Pi.zero_apply,phase_zero,one_mul]

theorem rot_add (φ ψ : Occ → ℝ) (x : H) : rot (φ+ψ) x = rot φ (rot ψ x) := by
  apply lp.ext
  funext μ
  rw [rot_apply,rot_apply,rot_apply,Pi.add_apply,phase_add,mul_assoc]

set_option maxHeartbeats 220000 in
theorem rot_continuous {ι : Type} [TopologicalSpace ι] (φ : ι → Occ → ℝ)
    (hc : ∀ μ, Continuous fun t => φ t μ) (v : H) :
    Continuous (fun t => rot (φ t) v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let f : Occ → ι → ℝ := fun μ t => ‖rot (φ t) v μ - rot (φ x) v μ‖^2
  have hf (μ : Occ) : Continuous (f μ) := by
    have hph : Continuous (fun t => phase (φ t μ)) :=
      ((Complex.continuous_ofReal.comp (hc μ)).mul continuous_const).cexp
    exact ((hph.mul continuous_const).sub continuous_const).norm.pow 2
  have hb (μ : Occ) (t : ι) : ‖f μ t‖ ≤ 4 * ‖v μ‖^2 := by
    unfold f
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ht := norm_sub_le (rot (φ t) v μ) (rot (φ x) v μ)
    rw [rot_apply,rot_apply,norm_mul,norm_mul,phase_norm,phase_norm,one_mul] at ht
    exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (by nlinarith)
  have he : (fun t => ∑' μ, f μ t) = (fun t => ‖rot (φ t) v - rot (φ x) v‖^2) :=
    funext fun t => (mass_sum (rot (φ t) v - rot (φ x) v)).tsum_eq
  have h : Continuous (fun t => ∑' μ, f μ t) := continuous_tsum hf ((mass_sum v).summable.mul_left 4) hb
  rw [he] at h
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sub_self,norm_zero,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (le_refl 0)]
    using (h.tendsto x).sqrt

def turn (φ : Occ → ℝ) : D →ₗᵢ[ℂ] D where
  toFun x := ⟨rot φ (j x), by
    obtain ⟨N,hx⟩ := below x
    exact ⟨N,fun μ hm => by rw [rot_apply,hx _ hm,mul_zero]⟩⟩
  map_add' x y := j.injective (show rot φ (j (x+y)) = rot φ (j x) + rot φ (j y)
    by rw [map_add,map_add])
  map_smul' c x := j.injective (show rot φ (j (c • x)) = c • rot φ (j x)
    by rw [map_smul,map_smul])
  norm_map' x := show ‖rot φ (j x)‖ = ‖x‖ by rw [LinearIsometry.norm_map,LinearIsometry.norm_map]

theorem turn_apply (φ : Occ → ℝ) (x : D) : j (turn φ x) = rot φ (j x) := rfl

#print axioms rot_continuous
end Particles
end ADM.Slice.WaveSharp
