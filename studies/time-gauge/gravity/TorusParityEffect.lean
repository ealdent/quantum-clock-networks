import TorusParityDistance

/-! # The even-occupation event measured in one wave pair -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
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

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def projector (k : Site) : Operator :=
  (2:ℂ)⁻¹ • (1 + (parity k).toContinuousLinearMap)

theorem project (k : Site) (x : ↥neutral) :
    projector k x = (2:ℂ)⁻¹ • (x + parity k x) := rfl

theorem idempotent (k : Site) (x : ↥neutral) : projector k (projector k x) = projector k x := by
  rw [project,project,map_smul,map_add,twice,add_comm (parity k x),← smul_add,
    ← two_smul ℂ,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),mul_one]

theorem project_symm (k : Site) (x y : ↥neutral) :
    ⟪projector k x,y⟫_ℂ = ⟪x,projector k y⟫_ℂ := by
  rw [project,project,inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,symmetric]
  rw [map_inv₀,map_ofNat]

theorem projection_entry (k : Site) (x : ↥neutral) (μ : AllOcc) :
    (projector k x).val μ = if Even (occupied k μ) then x.val μ else 0 := by
  change (2:ℂ)⁻¹ * (x.val μ + sign k μ * x.val μ) = _
  rcases Nat.even_or_odd (occupied k μ) with he|ho
  · rw [if_pos he,sign,he.neg_one_pow,one_mul,← two_mul,inv_mul_cancel_left₀ (by norm_num)]
  rw [if_neg (Nat.not_even_iff_odd.mpr ho),sign,ho.neg_one_pow]
  ring

def chance (k : Site) (x : ↥neutral) := ‖projector k x‖^2

theorem counting (k : Site) (x : ↥neutral) :
    chance k x = ∑' μ : AllOcc, if Even (occupied k μ) then ‖x.val μ‖^2 else 0 := by
  have ht : chance k x = ∑' μ : AllOcc, ‖(projector k x).val μ‖^2 := by
    unfold chance
    simpa using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (projector k x).val
  rw [ht]
  apply tsum_congr
  intro μ
  rw [projection_entry]
  split <;> simp

#print axioms idempotent
#print axioms project_symm
#print axioms counting

end ADM.Quantum.TorusAtlas.Clip.WaveParity
