import TorusOrbitEnergyStaticTrialFlux

/-! # Second differences of the implicit chart momentum -/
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

open TorusAtlas.Complementary (chart_estimate residualNormSq)
open TorusInterpolation (pair_entry potential_bound)
open LatticeGauge (square)
open LatticeLift (sym_scale)

theorem half_momentum_estimate (M : Margin u a e) (hd : d ∈ domain s a) (i j : I) :
    let S := scalarEq (u.core (offset e (middle d))) ((2/c)*exp (-d.1)) (trial u e d)
    let V := vectorEq (u.core (offset e (middle d))) (trial u e d)
    let E := halfStep (fun d => u.P (offset e d) i j) d
    avg (E*E) ≤ 100 * (avg (S*S) + avg (dot V V)) := by
  intro S V E
  have hp := chart_estimate (M.inside (middle_mem hd))
    (sym_scale (u.sym _) _) (trial_reads M hd) (trial_small M hd)
  have hj := pair_entry (trial u e d-u.P (offset e (middle d))) i j
  have he : (trial u e d-u.P (offset e (middle d))) i j = -E := (neg_sub _ _).symm
  rw [he,show -E * -E = E * E by ring] at hj
  change (103/400:ℝ)^2 * _ ≤ residualNormSq S V at hp
  have he' : 0 ≤ avg (E*E) := by rw [←pow_two]; exact square _
  rw [residualNormSq] at hp
  rw [←pow_two S]
  linarith only [hj,hp,he',potential_bound V,square S]

theorem offset_P_half (M : Margin u a e) (i j : I) :
    HalfJet s a 13 (fun d => u.P (offset e d) i j) := by
  let V := fun d => vectorEq (u.core (offset e (middle d))) (trial u e d)
  have h₀ := (trial_scalar M).mul (trial_scalar M)
  have h₁ := dot_jets (A:=V) (B:=V) (trial_vector M) (trial_vector M)
  have hu := ((offset_P M i j).seven (by decide)).mono (show 0 ≤ 7 by decide)
  refine ⟨(offset_P M i j).seven (by decide),?_⟩
  apply ((hu.ray (t:=1/2) (by norm_num)).sub (hu.scale (1/2))).interpolate
    (n:=14) _ (by decide) (by decide)
  apply ((h₀.add h₁).scale 100).mean.congr
  intro d hd
  rw [map_smul,map_add,smul_eq_mul]
  exact half_momentum_estimate M hd i j

theorem offset_drift_half (M : Margin u a e) (i j : I) :
    HalfJet s a 13 (fun d => shiftDrift u (offset e d) i j) := by
  let P := fun d => u.P (offset e d)
  let Q := fun d => (Quantum.g (u.core (offset e d))).q
  have hq := offset_q_taylor M
  have hp := offset_P_half M
  have hb : HalfJet s a 13 (fun d => both (Q d) (P d) i j) := by
    unfold both
    exact HalfJet.sum _ fun k _ => HalfJet.left (hq i k)
      (HalfJet.sum _ fun l _ => HalfJet.left (hq j l) (hp k l) (by decide)) (by decide)
  have ht : HalfJet s a 13 (fun d => pair (Q d) (P d)) := by
    unfold pair
    exact HalfJet.sum _ fun k _ => HalfJet.sum _ fun l _ =>
      HalfJet.left (hq k l) (hp k l) (by decide)
  have hm := ht.mul (hq i j).uniform (hq i j).variation (by decide)
  have hr : HalfJet s a 13 (fun d => TorusMetric.normal (Q d) (P d) i j) := by
    refine HalfJet.sub ?_ hm
    refine ⟨hb.small.scale _,(hb.defect.scale 2).congr ?_⟩
    intros; simp only [halfStep,Pi.smul_apply,smul_sub,smul_comm (2:ℝ) (1/2:ℝ)]
  have hz := HalfJet.left (offset_w_taylor M) hr (by decide)
  refine ⟨(offset_drift M i j).seven (by decide),(hz.defect.exp (-1)).congr ?_⟩
  intros
  simp only [halfStep,shiftDrift,drift,bend,Q,P,Pi.smul_apply,smul_eq_mul,neg_one_mul,
    offset,ttRay,smul_sub,smul_comm (exp _) (1/2:ℝ)]

#print axioms half_momentum_estimate
#print axioms offset_P_half
#print axioms offset_drift_half
end ADM.Quantum.Osgood
