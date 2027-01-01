import TorusForcePath

/-! # Local curvature density at a spatially constant metric

We keep both inverse metric factors and the volume density. The path may
vary arbitrarily in the scalar coordinate. Only its metric jet enters.
-/
noncomputable section
namespace ADM.Quantum.TorusStaticRic
open TorusSpace Wheeler Filter
open TorusModuli.Hamilton.Force (fixedScalar local_jet)
open EinsteinKinetic (MatJet)
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1000000

/-- At a constant background, the connection tangent is obtained by
raising the first Christoffel index of the perturbation with the original
inverse metric. Only the two differentiated terms of Ricci contribute. -/
def variation (w : Q) (X : Tensor R) : R :=
  pair (g w).dens (ricciChange chart 0 (levi chart X (g w).b))

theorem connection_zero {w : Q}
    (hq : ∀ i j k, chart.d k ((g w).q i j) = 0) : (g w).G = 0 := by
  change levi chart (g w).q (g w).b = 0
  funext a i j
  simp [levi,firstKind,hq]

theorem inverse_constant {w : Q}
    (hq : ∀ i j k, chart.d k ((g w).q i j) = 0) (i j k : I) :
    chart.d k ((g w).b i j) = 0 := by
  have h := (g w).db k
  rw [connection_zero hq] at h
  have hs : slice (0 : Connection R) k = 0 := rfl
  have ht : transpose (0 : Tensor R) = 0 := rfl
  rw [hs,ht,zero_act,act_zero,add_zero,add_zero] at h
  exact congrFun (congrFun h i) j

theorem ricci_zero {w : Q}
    (hq : ∀ i j k, chart.d k ((g w).q i j) = 0) : ricci chart (g w).G = 0 := by
  rw [connection_zero hq]
  funext i j
  simp [ricci,jac,dT,trace,diag,slice,zero_act,Finset.sum_apply]

theorem ric_zero {w : Q}
    (hq : ∀ i j k, chart.d k ((g w).q i j) = 0) : (g w).ric = 0 := by
  rw [Metric.ric,ricci_zero hq,pair_zero]

theorem connection_change {w : Q} {X : Tensor R} (hX : Sym X)
    (hq : ∀ i j k, chart.d k ((g w).q i j) = 0) :
    (g w).change (both (g w).b X) = levi chart X (g w).b := by
  funext a i j
  have h := congrArg Prod.snd ((g w).connection_derivative (both_sym (g w).b hX) a i j)
  have f (l : I) : firstKind chart (g w).q l i j = 0 := by simp [firstKind,hq]
  simpa only [Prod.snd_sum,jetMul,both_cancel _ _ (g w).reverse,f,mul_zero,zero_add,levi]
    using h.symm

private theorem ric_velocity {w : Q} {X : Tensor R} (hX : Sym X)
    (hq : ∀ i j k, chart.d k ((g w).q i j) = 0) :
    region.velocity w metric.ric (pack (X,0)) =
      pair (g w).b (ricciChange chart 0 (levi chart X (g w).b)) := by
  have h := congrArg Prod.snd (EinsteinKinetic.ricci_pair w (pack (X,0)))
  simp only [project_pack (X,0) hX,unpack_pack,ricci_zero hq,pair_zero,zero_add] at h
  rw [connection_zero hq,connection_change hX hq] at h
  exact h

/-- The local statement holds for general metric jets, including
non-affine curves. No assumption on a scalar-field jet is needed. -/
theorem variation_of_matJet {z : ℝ → Q} {X : Tensor R} (hX : Sym X)
    (hq : ∀ i j k, chart.d k ((g (z 0)).q i j) = 0)
    (hz : MatJet (fun t => (g (z t)).q) X) :
    JetVariation (fun t => (g (z t)).v * (g (z t)).ric) (variation (z 0) X) := by
  have fixed (t : ℝ) : g (fixedScalar z t) = g (z t) := rfl
  have hv := local_jet hz metric.v
  have hr := local_jet hz metric.ric
  simp only [read_v,fixed] at hv
  simp only [EinsteinKinetic.read_ric,fixed,ric_velocity hX hq] at hr
  have h := hv.mul hr
  rw [ric_zero hq,mul_zero,zero_add] at h
  rw [variation,Metric.dens,pair_comm,pair_mul,pair_comm]
  exact h

theorem variation_jet {z : ℝ → Q} {X : Tensor R} (hX : Sym X)
    (hq : ∀ i j k, chart.d k ((g (z 0)).q i j) = 0)
    (hz : ∀ᶠ t in 𝓝 (0:ℝ), (g (z t)).q = (g (z 0)).q + t • X) :
    JetVariation (fun t => (g (z t)).v * (g (z t)).ric) (variation (z 0) X) := by
  apply variation_of_matJet hX hq
  intro i j
  refine (JetVariation.line ((g (z 0)).q i j) (X i j)).congr ?_
  filter_upwards [hz] with t ht
  rw [ht]
  rfl

theorem variation_divergence (w : Q) (X : Tensor R)
    (hq : ∀ i j k, chart.d k ((g w).q i j) = 0) :
    variation w X = chart.div ((g w).current (levi chart X (g w).b)) := by
  rw [variation,← connection_zero hq,Metric.palatini]

theorem avg_variation (w : Q) (X : Tensor R)
    (hq : ∀ i j k, chart.d k ((g w).q i j) = 0) :
    avg (variation w X) = 0 := by
  rw [variation_divergence w X hq]
  simp only [Electric.Chart.div,map_sum,stokes,Finset.sum_const_zero]

#print axioms connection_zero
#print axioms inverse_constant
#print axioms ricci_zero
#print axioms connection_change
#print axioms variation_of_matJet
#print axioms variation_jet
#print axioms variation_divergence
#print axioms avg_variation
end ADM.Quantum.TorusStaticRic
