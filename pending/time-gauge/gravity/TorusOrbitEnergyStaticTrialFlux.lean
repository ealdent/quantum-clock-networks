import TorusOrbitEnergyStaticTrial

/-! # The midpoint momentum predictor has the exact canonical readings -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {m n k : ℕ} {f g h : ChartState → R}
open LatticeChart (scalarEq vectorEq)
open LatticeLift (kin flux pair_rate flux_left flux_scale_right)
open TorusMetric (normal bend drift)

open TorusAtlas.Complementary (Small actual_reads actual_small)

theorem linear_flux (q g P : Tensor R) (l : I) :
    LatticeExact.center (flux g ((1/2:ℝ) • P) l) =
      LatticeExact.center (flux (g-q) ((1/2:ℝ) • P) l) +
        (1/2:ℝ) • LatticeExact.center (flux q P l) := by
  have he := flux_left (g-q) q ((1/2:ℝ) • P) l
  rw [sub_add_cancel,flux_scale_right q] at he
  simp only [LatticeExact.center,he,map_add,map_smul,smul_sub,add_smul,smul_smul,smul_eq_mul]
  abel

theorem trial_vector (M : Margin u a e) (l : I) :
    JetBound s a 14 (fun d => vectorEq (u.core (offset e (middle d))) (trial u e d) l) := by
  let q := fun d => (Quantum.g (u.core (offset e d))).q
  have h (i j : I) := (offset_q_taylor M i j).change
  have hf : JetBound s a 14 (fun d => flux (q (middle d) - q d) (trial u e d) l) := by
    unfold flux
    refine JetBound.sum _ fun i _ => JetBound.sum _ fun j _ => ?_
    have p : JetBound s a 7 (fun d => trial u e d i j) :=
      ((offset_P M i j).seven (by decide)).scale _
    exact (p.mul ((h i j).d l)).sub
      (((p.mul (h l j)).d i).add ((p.mul (h i l)).d j))
  apply (hf.center.scale (-(1/2))).congr
  intro d hd
  have he := u.vector (M.inside hd) l
  rw [vectorEq] at he ⊢
  rw [linear_flux (q d) (q (middle d)),smul_add,smul_comm (-(1/2):ℝ) (1/2:ℝ),he,smul_zero,add_zero]

theorem trial_reads (M : Margin u a e) (hd : d ∈ domain s a) :
    TorusAtlas.Complementary.Reads (offset e (middle d)) (trial u e d) := by
  have h := actual_reads (M.inside hd)
  constructor
  · intro j
    rw [trial,pair_rate,map_smul,smul_eq_mul,h.1]
    simp only [offset,middle,ttRay,Prod.smul_fst,Pi.smul_apply,smul_eq_mul]
    ring
  intro i
  rw [trial,pair_rate,map_smul,smul_eq_mul,h.2]
  simp only [offset,middle,ttRay,Prod.smul_snd,coefficient,BoundedContinuousFunction.smul_apply,
    smul_eq_mul]
  ring

theorem trial_small (M : Margin u a e) (hd : d ∈ domain s a) :
    Small c (offset e (middle d)) (trial u e d) := by
  intro x i j
  have h := actual_small (M.inside hd) x i j
  unfold trial
  rw [smul_comm _ (1/2:ℝ),Pi.smul_apply,Pi.smul_apply,map_smul,smul_eq_mul,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : (1/2:ℝ) ≤ 1)).trans h

#print axioms trial_vector
#print axioms trial_reads
#print axioms trial_small
end ADM.Quantum.Osgood
