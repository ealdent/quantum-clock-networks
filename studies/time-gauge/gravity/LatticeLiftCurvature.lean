import LatticeLiftGeometry

/-! # Vanishing of the first scalar curvature variation on TT perturbations -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000

theorem ricci_jet (z : Q) (v : Fields J) :
    (region.prolong z v).tensor (ricci region.space metric.G) =
      jetT (ricci chart (g z).G)
        (ricciChange chart (g z).G ((g z).change
          (both (g z).b (unpack (project region.flip v)).1))) := by
  have hq := metric_prolongation z v
  have hb := (region.prolong z v).inverse_j metric (g z) hq (read_b z)
  have hc := (region.prolong z v).connection_j metric (g z)
    (both_sym _ (project_sym v)) hq hb
  rw [Prolong.ricci_j, hc, ricci_variation _ _ (g z).torsion]

theorem scalar_read (z : Q) : region.read z metric.ric = (g z).ric := by
  have he (i j : I) :
      region.read z (ricci region.space metric.G i j) = ricci chart (g z).G i j :=
    congrArg Prod.fst (congrFun (congrFun (ricci_jet z 0) i) j)
  simp only [Metric.ric,pair,map_sum,map_mul,he,read_b]

variable {h : Tensor R}

theorem scalar_linear (hh : Transverse h) :
    region.velocity (flat 0) metric.ric (pack (h,0)) = 0 := by
  let P := region.prolong (flat 0) (pack (h,0))
  have hb := P.tensor_eq metric.b (g (flat 0)).b (read_b (flat 0))
  have hr := ricci_jet (flat 0) (pack (h,0))
  rw [project_pack _ hh.sym, unpack_pack, HJ.origin_inverse, delta_both, HJ.origin_ricci] at hr
  have hp := P.pair_j metric.b (ricci region.space metric.G)
  rw [hb,hr,jetPair_eq,pair_zero,pair_zero,zero_add,HJ.origin_inverse] at hp
  unfold P at hp
  rw [Region.prolong_apply] at hp
  have ht := hh.trace
  rw [pair_delta,diag] at ht
  rw [Metric.ric,(Prod.mk.inj hp).2,pair_delta,diag]
  simp only [HJ.ricci_transverse hh.sym hh.trace hh.div,← Finset.mul_sum,Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  have he (k : I) : (∑ i, chart.d k (chart.d k (h i i))) = 0 := by
    simpa only [map_sum,map_zero] using congrArg (fun a => chart.d k (chart.d k a)) ht
  simp only [he,Finset.sum_const_zero,neg_zero,mul_zero]

theorem scalar_quadratic (hh : Transverse h) :
    ∃ G, Taylor h G ∧ ∀ᶠ t in 𝓝 (0:ℝ), (g (path h t)).ric = t^2 • G t := by
  apply (path_scalar hh).peel_twice hh
  · rw [path_start,Metric.ric,HJ.origin_ricci,pair_zero]
  · simpa only [path,scalar_read,scalar_linear hh] using
      (region.jet (flat 0) metric.ric (pack (h,0))).base

#print axioms scalar_quadratic
end ADM.Quantum.LatticeLift
