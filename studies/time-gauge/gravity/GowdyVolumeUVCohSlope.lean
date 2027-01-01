import GowdyVolumeUVCohDecay
import GowdyVolumeUVKickLip

/-! # First-order vacuum response to undoing the momentum shear -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Coherence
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


open Product (entry entry_ket entry_le entry_inner)
variable {x y z w : Radiation} {n : ℕ}

theorem pair_slope (hk : k ≠ 0) (b : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℂ)+1)*⟪atSite k b n (ket 1),ket 0⟫_ℂ)
      atTop (𝓝 (-Complex.I * (shearScale b:ℂ) * k)) := by
  let u (n : ℕ) := -shearRate (omega k n) b
  have hu (n : ℕ) : u n ≠ 0 := neg_ne_zero.mpr
    (div_ne_zero (Real.exp_pos _).ne' (omega_ne hk _))
  have ht : Tendsto u atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [u] using (rate_vanish k b).neg,
      Eventually.of_forall hu⟩
  let c := -(2*shearScale b*k)
  have he (n : ℕ) : c = ((n:ℝ)+1)*u n := by
    rw [show u n = -shearRate (omega k n) b from rfl,mul_neg,scaled_rate]
  have hd := (hasDerivAt_iff_tendsto_slope.mp centered_vac_deriv).comp ht
  have hd' := hd.const_mul (c:ℂ)
  convert hd' using 2
  · rename_i n
    simp only [Function.comp_apply,slope_def_module,sub_zero,centered_zero,
      ket_apply,one_ne_zero,↓reduceIte,Complex.real_smul,Complex.ofReal_inv]
    rw [atSite,LinearIsometryEquiv.inner_map_eq_flip,centered_symm,coord,he n]
    change ((n:ℂ)+1)*centered (u n) (ket 0) 1 = _
    have hn : (u n:ℂ) ≠ 0 := by exact_mod_cast hu n
    push_cast
    field_simp
  · unfold c
    push_cast
    ring

theorem shift_mean (hk : k ≠ 0) (b : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℂ)+1) *
      (⟪atSite k b n (ket 1),ground.val⟫_ℂ * ⟪ground.val,atSite k b n (ket 0)⟫_ℂ))
      atTop (𝓝 (-Complex.I * (shearScale b:ℂ) * k)) := by
  have ht : Tendsto (fun n => atSite k b n (ket 0)) atTop (𝓝 (ket 0)) := by
    simpa only [Function.comp_def,centered_zero,atSite] using
      (centered_joint.tendsto (0,ket 0)).comp
        ((rate_vanish k b).prodMk_nhds tendsto_const_nhds)
  have hp := (pair_slope hk b).mul ((tendsto_const_nhds (x := ket 0)).inner (𝕜 := ℂ) ht)
  simpa only [inner_self_eq_norm_sq_to_K,ket_norm,one_pow,Complex.ofReal_one,
    RCLike.ofReal_one,mul_one,mul_assoc,ground] using hp

#print axioms pair_slope
#print axioms shift_mean

end ADM.Gowdy.VolumeUV.Coherence
