import GowdyVolumeMovingModel
import GowdyVolumeGraphMesh

/-! # Uniform lower bound on the moving-coordinate rotor

The original rotor at zero second-field step keeps exactly the first
momentum and the first spatial gradient. The proof uses that operator
as a lower comparison on the same Hilbert space for every second step.
-/
noncomputable section
namespace ADM.Gowdy.VolumeMoving
open VolumeGraph (fixed spacing spacing_pos square square_sa square_inner square_smul diff)
open VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

open VolumeRotor (Space lattice)
variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar b : ℝ)
local notation "A" => lattice N m δ η hbar

open VolumeGraph (meshGap siteEnergy)
local notation "Z" => lattice N m δ 0 hbar

private theorem zero_M (i : ZMod N) (x : Space N m) : (Z).M i x = 0 := by
  ext c
  simp only [VolumeRotor.M_apply,VolumeRotor.factor,mul_zero,zero_mul,div_zero,
    Complex.ofReal_zero,PiLp.zero_apply]

private theorem zero_ψ (i : ZMod N) (x : Space N m) : (Z).ψ i x = 0 := by
  ext c
  simp only [VolumeRotor.ψ_apply,VolumeRotor.readPsi,zero_mul,Complex.ofReal_zero,
    PiLp.zero_apply]

private theorem compare_site (i : ZMod N) (x : Space N m) :
    siteEnergy Z b i x ≤ siteEnergy (adjust A b) b i x := by
  have he : diff (Z).ψ i x = 0 := by
    rw [diff,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      zero_ψ,zero_ψ,sub_zero,smul_zero]
  rw [siteEnergy,zero_M,he,map_zero,map_zero,smul_zero,norm_zero,
    zero_pow (by decide : 2 ≠ 0),add_zero,add_zero,siteEnergy]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem compare_first (x : Space N m) :
    (⟪x,VolumeGraph.C Z b x⟫_ℂ).re ≤ (⟪x,C A b x⟫_ℂ).re := by
  rw [C,VolumeGraph.C_inner,VolumeGraph.C_inner]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => compare_site δ η hbar b i x)
    (mul_nonneg (by positivity) (spacing_pos N).le)

theorem mesh_lower {a u s : ℝ} (ha : 0 < a) (hu : 0 < u) (hh : u ≤ |hbar|) (hb : s ≤ b)
    (hN : 2 ≤ N) (hd : 0 < δ) (hsmall : δ ≤ a) (hspan : 8*a ≤ (m:ℝ)*δ)
    (x : Space N m) :
    (N:ℝ)^2 * meshGap a u s * ‖x‖^2 ≤ (⟪x,C A b x⟫_ℂ).re :=
  (VolumeGraph.mesh_lower δ 0 hbar b ha hu hh hb hN hd hsmall hspan x).trans
    (compare_first δ η hbar b x)

theorem physical_mesh_lower {a u s : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hh : u ≤ |hbar|) (hb : s ≤ b)
    (hN : 2 ≤ N) (hd : 0 < δ) (hsmall : δ ≤ a) (hspan : 8*a ≤ (m:ℝ)*δ)
    (x : fixed A) :
    (N:ℝ)^2 * meshGap a u s * ‖x‖^2 ≤ (⟪x,(physical A).C b x⟫_ℂ).re := by
  change (N:ℝ)^2 * meshGap a u s * ‖(x : Space N m)‖^2 ≤
    (⟪(x : Space N m),((physical A).C b x : Space N m)⟫_ℂ).re
  rw [physical_C]
  exact mesh_lower δ η hbar b ha hu hh hb hN hd hsmall hspan x.val


#print axioms compare_first
#print axioms mesh_lower
#print axioms physical_mesh_lower
end ADM.Gowdy.VolumeMoving
