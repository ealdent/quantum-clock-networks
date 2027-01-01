import TorusCounterflowEvent

/-! # Full localization up to translations for a single balanced occupation ket -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace
open Charge (outside wave budget radius)
open Sector (Supported carrier carrier_iff Restricted vacuumSet)
open TorusAtlas.Clip.Defect (Escaped Regular)
open TorusAtlas.Clip.Boundary (particles)
open TorusRead (balanced balanced_unit)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window domain domain_iff)
open Chart (canonical)
variable {s c a r h : ℝ} {u : Atlas s c}

open Sector (rad root totalNoise)
open TorusQuantum (Mode)

theorem localized (hr : 0 < r) (b : Bool) : Localized (target r b) (launch r b) := by
  refine ⟨fun h _ => ket_unit _ (zero (level r h) b),?_⟩
  intro U hU η hη
  obtain ⟨S,d,hd,hV⟩ := centered_cylinder hU
  let F := embed S
  let m := (Fintype.card (Mode S):ℝ)
  have ht : Tendsto (fun h : ℝ => h/(d/2)^2 * m) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_div,zero_mul] using (((tendsto_id :
      Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds).div_const
        ((d/2)^2)).mul_const m
  filter_upwards [self_mem_nhdsWithin,ht.eventually (ge_mem_nhds hη),
    (root_limit F hr b).eventually (Metric.ball_mem_nhds _ (half_pos hd))]
    with h hh hbound hm f hf hb hi _ he
  let μ := occ (level r h) b
  rw [launch,packet,ket_mass]
  have ht' := (Sector.total_integral F μ).1.const_mul (h/(d/2)^2)
  refine le_trans ?_ hbound
  change (∫ z, f z * Charge.density μ z ∂law AllMode) ≤
    h/(d/2)^2 * (Fintype.card (Mode S):ℝ)
  rw [← (Sector.total_integral F μ).2,← integral_const_mul]
  refine integral_mono (Charge.integrable_test hf hb μ) ht' fun z => ?_
  simp only [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hn : 0 < h := hh
  have hy := Sector.total_nn F μ z
  by_cases hs : h * totalNoise F μ z < (d/2)^2
  · have hx := Sector.near_root F hn.le μ z (half_pos hd) hs
    have hc : dist (rad F (Real.sqrt h • z)) (rad F (target r b)) < d :=
      (dist_triangle _ (root F h μ) _).trans_lt ((add_lt_add hx
        (Metric.mem_ball.mp hm)).trans_eq (add_halves d))
    rw [aligned_zero hr.le hd hV hi he hc]
    positivity
  refine (le_abs_self _).trans ((hb z).trans ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  exact le_of_not_gt hs

#print axioms localized

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
