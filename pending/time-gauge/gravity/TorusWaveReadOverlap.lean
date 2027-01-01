import TorusWaveReadGap

/-! # Distinct launch energies force asymptotically orthogonal quantum packets -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveRead
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

variable {A : Family} {α β : Labels} {L K : ℝ} {p q : ℝ → ↥neutral}

theorem almost_orthogonal (hl : Center A s α L) (hk : Center A s β K)
    (hp : Localized α p) (hq : Localized β q) (hne : K ≠ L) :
    Tendsto (fun h => ‖⟪p h,q h⟫_ℂ‖) (𝓝[>] 0) (𝓝 0) := by
  have hkl : 0 < ‖(K:ℂ)-(L:ℂ)‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))
  have ht := ((central hl hp).add (central hk hq)).div_const ‖(K:ℂ)-(L:ℂ)‖
  rw [zero_add,zero_div] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with h hh
  let B := (A h).H s
  have hs : ⟪B (p h),q h⟫_ℂ = ⟪p h,B (q h)⟫_ℂ :=
    ((A h).hermitian s).isSymmetric _ _
  have he : ((K:ℂ)-(L:ℂ))*⟪p h,q h⟫_ℂ =
      ⟪B (p h) - (L:ℂ) • p h,q h⟫_ℂ - ⟪p h,B (q h) - (K:ℂ) • q h⟫_ℂ := by
    rw [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,hs]
    ring
  rw [le_div_iff₀ hkl,mul_comm,← norm_mul,he]
  refine (norm_sub_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans_eq ?_) ((norm_inner_le_norm _ _).trans_eq ?_))
  · rw [hq.unit _ hh,mul_one]
  · rw [hp.unit _ hh,one_mul]

def remove (x y : ↥neutral) := y - ⟪x,y⟫_ℂ • x

theorem orthogonal {x : ↥neutral} (hx : ‖x‖ = 1) (y : ↥neutral) :
    ⟪x,Capped.normalize (remove x y)⟫_ℂ = 0 := by
  rw [Capped.normalize,inner_smul_right,remove,inner_sub_right,inner_smul_right,
    inner_self_eq_norm_sq_to_K,hx]
  simp

#print axioms almost_orthogonal
#print axioms orthogonal

end ADM.Quantum.TorusAtlas.Clip.WaveRead
