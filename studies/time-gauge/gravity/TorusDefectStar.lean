import TorusDefectAlgebra

/-! # Reversing a measurement operation -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite (End)
variable {j : I} {B : ℝ → End}

theorem probe_norm (S : Finset Site) (j : I) (θ h : ℝ) : ‖probe S j θ h‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact ((rotation _ _).norm_map x).le

theorem probe_star (S : Finset Site) (j : I) (θ h : ℝ) :
    star (probe S j θ h) = probe S j (-θ) h := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  change ⟪y, (probe S j θ h).adjoint x⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right,probe,probe,neg_mul]
  change ⟪rotation _ _ y,x⟫_ℂ = ⟪y,rotation _ _ x⟫_ℂ
  rw [← (rotation (omitted S j) (θ*h)).inner_map_map y (rotation _ _ x),cancel]

theorem star_norm (A : End) : ‖star A‖ = ‖A‖ :=
  ContinuousLinearMap.adjoint.norm_map A

theorem Regular.star_op (hb : Regular j B) : Regular j (fun h => star (B h)) := by
  obtain ⟨C,hC⟩ := hb.bounded
  refine ⟨⟨C,hC.mono fun h hc => (star_norm (B h)).trans_le hc⟩,fun θ => ?_⟩
  refine (hb.small (-θ)).congr fun p => ?_
  unfold deviation
  have sub (X Y : End) : star (X-Y) = star X - star Y := map_sub ContinuousLinearMap.adjoint X Y
  have mul (X Y : End) : star (X*Y) = star Y * star X := ContinuousLinearMap.adjoint_comp X Y
  rw [← star_norm (probe p.1 j (-θ) p.2 * B p.2 - B p.2 * probe p.1 j (-θ) p.2),
    sub,mul,mul,probe_star,neg_neg]
  exact norm_sub_rev (_ : End) (_ : End)

#print axioms probe_norm
#print axioms probe_star
#print axioms star_norm
#print axioms Regular.star_op

end ADM.Quantum.TorusAtlas.Clip.Defect
