import TensorCubicReadBasis

/-! # Normalized states realizing the first-order interference readings -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

namespace Readout
open Binary
open scoped ComplexConjugate

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {p q : E} (hp : ‖p‖ = 1) (ho : ⟪p,q⟫_ℂ = 0)

def ray (p q : E) (a : ℝ) : E :=
  ((‖p + (a:ℂ) • q‖:ℂ)⁻¹) • (p + (a:ℂ) • q)

include hp ho in
theorem ray_unit (a : ℝ) : ‖ray p q a‖ = 1 := by
  have hn : p+(a:ℂ) • q ≠ 0 := by
    intro he
    have hh := congrArg (fun v => ⟪p,v⟫_ℂ) he
    dsimp only at hh
    rw [inner_add_right,inner_smul_right,ho,mul_zero,add_zero,self_eq hp,inner_zero_right] at hh
    exact one_ne_zero hh
  rw [ray,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

include hp in
theorem ray_start (q : E) : ray p q 0 = p := by simp [ray,hp]

include hp in
theorem ray_scale (q : E) :
    Tendsto (fun a : ℝ => (‖p+(a:ℂ) • q‖:ℂ)⁻¹) (𝓝 (0:ℝ)) (𝓝 1) := by
  have e : Continuous (fun a : ℝ => (‖p+(a:ℂ) • q‖:ℂ)) := by fun_prop
  simpa [hp] using ((e.continuousAt (x:=0)).tendsto.inv₀ (by simp [hp]))

include hp ho in
theorem ray_base : Tendsto (fun a => ⟪p,ray p q a⟫_ℂ) (𝓝 (0:ℝ)) (𝓝 1) := by
  simp only [ray,inner_smul_right,inner_add_right,self_eq hp,ho,mul_zero,add_zero,mul_one]
  exact ray_scale hp q

include hp in
theorem ray_first (q v : E) (hv : ⟪p,v⟫_ℂ = 0) :
    Tendsto (fun a => ⟪v,ray p q a⟫_ℂ / (a:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝 ⟪v,q⟫_ℂ) := by
  have hv' : ⟪v,p⟫_ℂ = 0 := by rw [← inner_conj_symm v p,hv,map_zero]
  have h := ((ray_scale hp q).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))).mul_const ⟪v,q⟫_ℂ
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hn : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  rw [ray,inner_smul_right,inner_add_right,inner_smul_right,hv',zero_add]
  field_simp

end

#print axioms ray_unit
#print axioms ray_first

end Readout

end Window

end ADM.Quantum.HJ.TensorCubic
