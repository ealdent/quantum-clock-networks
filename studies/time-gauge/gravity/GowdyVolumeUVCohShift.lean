import GowdyVolumeUVCohSlope

/-! # Uniform bound and weak limit of the rescaled change of probe -/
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

def shift (k b : ℝ) (n : ℕ) : Radiation →L[ℂ] Radiation :=
  ((n:ℂ)+1) • (entry ground n (atSite k b n (ket 0)) (atSite k b n (ket 1)) - probe n 0 1)

def lip := ‖kickVelocity 0‖ + ‖kickVelocity 1‖

theorem lip_nonneg : 0 ≤ lip := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem shift_le (k b : ℝ) (n : ℕ) (x : Radiation) :
    ‖shift k b n x‖ ≤ lip * |2 * shearScale b * k| * ‖x‖ := by
  let U := atSite k b n
  let t := shearRate (omega k n) b
  have hk (j : ℕ) : ‖U (ket j) - ket j‖ ≤ ‖kickVelocity j‖ * |t| :=
    centered_ket_bound j t
  have he (j : ℕ) : ‖U (ket j)‖ = 1 := by rw [U.norm_map,ket_norm]
  have hn : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [shift,probe,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    norm_smul,hn,Product.entry_sub,← scaled_rate k b n,abs_mul,
    abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  have hv := (norm_add_le _ _).trans (add_le_add
    (entry_le ground n (U (ket 0) - ket 0) (U (ket 1)) x)
    (entry_le ground n (ket 0) (U (ket 1) - ket 1) x))
  rw [he,ket_norm,mul_one,one_mul] at hv
  refine (mul_le_mul_of_nonneg_left (hv.trans (add_le_add
    (mul_le_mul_of_nonneg_right (hk 0) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hk 1) (norm_nonneg _)))) (by positivity : 0 ≤ (n:ℝ)+1)).trans ?_
  unfold t lip
  exact le_of_eq (by ring)

theorem shift_word (k b : ℝ) (f g : Word ground) :
    ∀ᶠ n in atTop, ⟪Product.ket f,shift k b n (Product.ket g)⟫_ℂ =
    ((n:ℂ)+1) * (⟪atSite k b n (ket 1),ground.val⟫_ℂ *
      ⟪ground.val,atSite k b n (ket 0)⟫_ℂ) * ⟪Product.ket f,Product.ket g⟫_ℂ := by
  filter_upwards [Product.tail_entry_value ground
    (fun n => entry ground n (atSite k b n (ket 0)) (atSite k b n (ket 1)))
    (fun n => atSite k b n (ket 0)) (fun n => atSite k b n (ket 1))
    (fun n => entry_ket ground n _ _) f g,
    Product.tail_entry_value ground (fun n => probe n 0 1)
    (fun _ => ket 0) (fun _ => ket 1) (fun n => entry_ket ground n _ _) f g] with n hu hv
  rw [shift,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,inner_smul_right,
    inner_sub_right,hu,hv]
  simp [ground,coord,ket_apply,mul_assoc]

theorem shift_tail (hk : k ≠ 0) (b : ℝ) (x z : Radiation) :
    Tendsto (fun n => ⟪x,shift k b n z⟫_ℂ) atTop
      (𝓝 (-Complex.I * (shearScale b:ℂ) * k * ⟪x,z⟫_ℂ)) :=
  Product.tail_site_limit ground _ (shift_le k b) (shift_mean hk b) (shift_word k b) x z

#print axioms lip_nonneg
#print axioms shift_le
#print axioms shift_word
#print axioms shift_tail

end ADM.Gowdy.VolumeUV.Coherence
