import LatticeChargeBase

/-! # The quadratic limit along arbitrary smooth curves

Only first variations enter. In particular there is no need for an
independent assumption about second-order counterterms. -/
noncomputable section
namespace ADM.Quantum.LatticeCharge
open TorusSpace Wheeler Filter
open TensorForm (Index Ray vector)
open LatticeTT (mode pol)
open HJ (rescale background movedMomentum movedTangent)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

theorem product_limit {F G : ℝ → R} {f g : R}
    (hf : Variation F f) (hg : Variation G g) (ef : F 0 = 0) (eg : G 0 = 0) :
    Tendsto (fun t : ℝ => avg (F t * G t) / t^2) (𝓝[≠] 0) (𝓝 (avg (f*g))) := by
  have h : Variation (fun t => F t * secant G g t) (f*g) := by
    intro x
    refine ((hf x).mul (hg x)).congr ?_
    filter_upwards with y
    by_cases e : y.1 = 0
    · simp [e]
    rw [secant_eval F f _ e,secant_eval (fun t => F t * secant G g t) _ _ e,ef,secant_zero,
      zero_mul,map_zero,sub_zero,map_mul,sub_zero,div_mul_eq_mul_div]
  have d := h.average
  rw [hasDerivAt_iff_tendsto_slope_zero] at d
  refine d.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  rw [zero_add,ef,zero_mul,map_zero,sub_zero,secant,if_neg hn,eg,sub_zero,
    mul_smul_comm,map_smul,smul_eq_mul,smul_eq_mul]
  field_simp

theorem pairing_limit {F G : ℝ → Fields J} {f g : Fields J}
    (hf : ∀ i, Variation (fun t => F t i) (f i)) (hg : ∀ i, Variation (fun t => G t i) (g i))
    (ef : F 0 = 0) (eg : G 0 = 0) :
    Tendsto (fun t : ℝ => pairing (F t) (G t) / t^2) (𝓝[≠] 0) (𝓝 (pairing f g)) := by
  simp only [pairing_def,Finset.sum_div]
  exact tendsto_finset_sum _ (fun i _ => product_limit (hf i) (hg i)
    (congrFun ef i) (congrFun eg i))

/-- In the translated momentum variable, only the first spatial derivative
of the configuration perturbation is needed in this test. -/
theorem spatial_limit (s c : ℝ) (j : I) {z : ℝ → Q} {P : ℝ → Fields J}
    {v p : Fields J} (hz : z 0 = rescale s background) (hP : P 0 = 0)
    (hq : ∀ i, Variation (fun t => chart.d j ((z t).val i)) (chart.d j (v i)))
    (hp : ∀ i, Variation (fun t => P t i) (p i)) :
    Tendsto (fun t => spatial (z t) (movedMomentum c (z t) (P t)) (axisShift j) / t^2)
      (𝓝[≠] 0) (𝓝 (pairing p (partialField j v))) := by
  simp only [spatial_move]
  simp only [spatial_axis]
  exact pairing_limit (G := fun t => partialField j (z t).val) hp hq hP
    (by simp only [hz,background_fixed])

/-- The existing local variation rule also computes derivatives on
curved paths, whenever the first variations of the spatial jets are
given. The metric part of v is symmetric. -/
theorem label_variation {z : ℝ → Q} {v : Fields J}
    (hv : project region.flip v = v)
    (hq : ∀ i, JetVariation (fun t => (z t).val i) (v i)) (a : L) :
    JetVariation (fun t => region.read (z t) a) (region.velocity (z 0) a v) := by
  have e := Density.variation (F := fun t => (z t).val) hq
    (fun t => region.valid_expr a (z t))
  simp only [Region.expr_eval] at e
  rwa [Region.velocity,LinearMap.comp_apply,hv,Density.tangent_eq]

theorem volume_momentum_variation {z : ℝ → Q} {v : Fields J}
    (hv : project region.flip v = v)
    (hq : ∀ i, JetVariation (fun t => (z t).val i) (v i)) (i : J) :
    Variation (fun t => HJ.momentumAt (z t) HJ.volume i)
      (HJ.hessianAt (z 0) HJ.volume v i) := by
  simp only [HJ.volume,HJ.momentumAt_label,HJ.hessianAt_label]
  exact (label_variation hv hq (region.momenta metric.v i)).base

/-- Transfer to the original ADM momentum. Its velocity now includes
the spatially varying derivative of the exact volume covector. -/
theorem physical_limit (s c : ℝ) (j : I) {z : ℝ → Q} {P : ℝ → Fields J}
    {v p : Fields J} (hz : z 0 = rescale s background)
    (hP : P 0 = movedMomentum c (z 0) 0) (hv : project region.flip v = v)
    (hq : ∀ i, JetVariation (fun t => (z t).val i) (v i))
    (hp : ∀ i, Variation (fun t => P t i) (movedTangent c (z 0) v p i)) :
    Tendsto (fun t => spatial (z t) (P t) (axisShift j) / t^2)
      (𝓝[≠] 0) (𝓝 (pairing p (partialField j v))) := by
  let W := fun t => P t - c • HJ.momentumAt (z t) HJ.volume
  have hW : W 0 = 0 := by simp only [W,hP,movedMomentum,add_zero,sub_self]
  have hw (i : J) : Variation (fun t => W t i) (p i) := by
    have d := (hp i).sub ((volume_momentum_variation hv hq i).smul c)
    simpa only [W,movedTangent,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,
      add_sub_cancel_left] using d
  have e (t : ℝ) : movedMomentum c (z t) (W t) = P t := add_sub_cancel _ _
  simpa only [e] using spatial_limit s c j (v := v) hz hW (fun i => ((hq i).d j).base) hw

#print axioms product_limit
#print axioms pairing_limit
#print axioms spatial_limit
#print axioms volume_momentum_variation
#print axioms physical_limit
end ADM.Quantum.LatticeCharge
