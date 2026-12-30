import TorusStripeGauge

/-! # Linearized intrinsic curvature on the forced metric velocity -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open TorusAtlas.Complementary (lap lap_apply lap_one)
open Helix (anisotropy)
open HJ (origin_inverse ricci_transverse)

theorem lap_cos : lap (cs 0) = -cs 0 := by
  simp [lap_apply,Fin.sum_univ_three,d_cs,d_sn]

theorem lap_mode (i j : I) : lap (frame mode i j) = -(frame mode i j) := by
  rw [frame_mode]
  fin_cases i <;> fin_cases j <;> simp [block,lap_cos]

theorem lap_axis (i j : I) : lap (frame anisotropy i j) = 0 := by
  have ht : lap 2 = 0 := by rw [show (2:R) = 1 + 1 by ring,map_add,lap_one,zero_add]
  rw [frame_axis]
  fin_cases i <;> fin_cases j <;> simp [block,lap_one,ht]

def crest (p : ℝ) : Tensor R := (factor p * p) • frame mode

theorem lap_rate (p : ℝ) (i j : I) :
    lap (frame (rate p) i j) = (-2 : ℝ) • crest p i j := by
  simp only [rate,map_add,map_smul,Pi.add_apply,Pi.smul_apply,lap_mode,lap_axis,smul_zero,
    zero_add,smul_neg,crest,smul_smul]
  rw [show (-2:ℝ) * (factor p*p) = -(2 * factor p * p) by ring,neg_smul]

theorem read_ricci (z : Q) (i j : I) :
    region.read z (ricci region.space metric.G i j) = ricci chart (g z).G i j :=
  congrArg Prod.fst (congrFun (congrFun (LatticeLift.ricci_jet z 0) i) j)

theorem velocity_ricci (p : ℝ) (i j : I) :
    region.velocity (flat 0) (ricci region.space metric.G i j)
      (pack (frame (rate p),0)) = crest p i j := by
  have hb := free_rate p
  have he := LatticeLift.ricci_jet (flat 0) (pack (frame (rate p),0))
  rw [project_pack _ hb.sym,unpack_pack,origin_inverse,delta_both] at he
  have e := congrFun (congrFun he i) j
  simp only [Prolong.tensor,Wheeler.Region.prolong_apply,jetT] at e
  rw [(Prod.mk.inj e).2,ricci_transverse hb.sym hb.trace hb.div]
  change half R * -lap (frame (rate p) i j) = _
  rw [lap_rate]
  apply eval_ext; intro x
  rw [map_mul,map_neg,map_smul,smul_eq_mul,show eval x (half R) = 1/2 from rfl]
  ring

#print axioms velocity_ricci

end ADM.Quantum.TorusAtlas.Stripe
