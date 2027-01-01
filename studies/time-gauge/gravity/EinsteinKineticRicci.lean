import EinsteinKineticLapse

/-! No curvature source for the lapse constraint at first order. This
is a local scalar-curvature statement for all TT data, obtained by
contracting the variation of Ricci on the actual ADM metric. -/
noncomputable section
namespace ADM.Quantum.EinsteinKinetic
open EinsteinVertex TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

open Wheeler

theorem ricci_pair (z : Q) (v : Fields J) :
    (region.prolong z v).j metric.ric =
    ((g z).ric,
      pair (-(both (g z).b (unpack (project region.flip v)).1))
        (ricci chart (g z).G) +
      pair (g z).b (ricciChange chart (g z).G
        ((g z).change (both (g z).b (unpack (project region.flip v)).1)))) := by
  have hq := metric_prolongation z v
  have hb := (region.prolong z v).inverse_j metric (g z) hq (read_b z)
  have hc := (region.prolong z v).connection_j metric (g z)
    (both_sym _ (project_sym v)) hq hb
  rw [Metric.ric,Prolong.pair_j,hb,Prolong.ricci_j,hc,ricci_variation _ _ (g z).torsion,
    jetPair_eq]
  rfl

theorem read_ric (z : Q) : region.read z metric.ric = (g z).ric :=
  congrArg Prod.fst (ricci_pair z 0)

theorem flat_ric : (g (flat 0)).ric = 0 := by
  rw [Metric.ric,HJ.origin_ricci,pair_zero]

theorem velocity_ric {h : Tensor R} (hh : PhysicalTT h) :
    region.velocity (flat 0) metric.ric (pack (h,0)) = 0 := by
  have e := congrArg Prod.snd (ricci_pair (flat 0) (pack (h,0)))
  simp only [HJ.origin_inverse,project_pack (h,0) hh.symm,unpack_pack,delta_both,
    HJ.origin_ricci,pair_zero,zero_add,pair_delta] at e
  refine e.trans ?_
  rw [diag]
  simp only [HJ.ricci_transverse hh.symm hh.traceFree hh.transverse]
  rw [← mul_sum,sum_neg_distrib,sum_comm]
  have z (i : I) : ∑ j, chart.d i (chart.d i (h j j)) = 0 := by
    rw [← map_sum,← map_sum]
    change chart.d i (chart.d i (diag h)) = 0
    rw [zero_trace hh,map_zero,map_zero]
  simp only [z,sum_const_zero,neg_zero,mul_zero]

theorem ric_jet {h : Tensor R} (hh : PhysicalTT h) :
    JetVariation (fun t => (g (lift h t)).ric) 0 := by
  simpa only [read_ric,velocity_ric hh,lift] using
    (truncated_jet hh.symm hh.traceFree).local_jet metric.ric

def spatial (h : Tensor R) (n : ℝ → R) (t : ℝ) :=
  avg (lapse n t * ((g (lift h t)).v * (g (lift h t)).ric))

theorem lapse_curvature {h : Tensor R} {n : ℝ → R} {n' : R}
    (hh : PhysicalTT h) (hn : JetVariation n n') :
    Tendsto (fun t : ℝ => (spatial h n t - t^2 * quadratic h) / t^3)
      (𝓝[≠] 0) (𝓝 (cubic h)) := by
  let f := fun t => n t * ((g (lift h t)).v * (g (lift h t)).ric)
  have u : JetVariation f 0 := by
    simpa only [lift_zero,flat_ric,mul_zero,zero_mul,zero_add] using
      hn.mul ((v_jet hh).mul (ric_jet hh))
  have z : avg (f 0) = 0 := by simp [f,flat_ric]
  have a := (truncated_jet hh.symm hh.traceFree).cubic_limit
  have b := hasDerivAt_iff_tendsto_slope.mp u.base.average
  rw [map_zero] at b
  rw [← add_zero (cubic h)]
  refine (a.add b).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  rw [slope_def_field,sub_zero,z,sub_zero,spatial,lapse,add_mul,one_mul,mul_assoc (T t ^ 2),
    map_add,avg_T_sq]
  change (action (lift h t) - t^2 * quadratic h)/t^3 + avg (f t)/t =
    (action (lift h t) + t^2 * avg (f t) - t^2 * quadratic h)/t^3
  field_simp
  ring

#print axioms ricci_pair
#print axioms velocity_ric
#print axioms ric_jet
#print axioms lapse_curvature
end ADM.Quantum.EinsteinKinetic
