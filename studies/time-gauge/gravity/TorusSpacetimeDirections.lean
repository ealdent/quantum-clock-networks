import TorusSpacetimeBasis
import TorusSpacetimeRegular

/-! # Directional derivatives in the moving frame -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


open TorusMetric Homogeneous
variable {s c : ℝ} {u : Atlas s c}

theorem direction_eval (X : Vec R) (q : R) (p : Point) :
    eval p (chart.dir X q) =
      fderiv ℝ (fun x => eval x q) p (fun i => eval p (X i)) := by
  have he (v : Point) : (∑ i, v i • axis i) = v := by
    ext i
    simp [sum_apply,axis]
  conv_rhs => rw [← he (fun i => eval p (X i))]
  simp only [Electric.Chart.dir,map_sum,map_mul,d_eval,map_smul,smul_eq_mul]

private theorem product_zero {g : ℝ → ℝ} (h : ContinuousAt g 0) :
    HasDerivAt (fun t => t*g t) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Tendsto.congr' ?_ (h.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [zero_add,zero_mul,sub_zero,smul_eq_mul,inv_mul_cancel_left₀ (show t ≠ 0 from ht)]

theorem jet_direction {y : Field} {a : R} (h : JetVariation y a) (p : Point) (v : Tangent) :
    HasDerivAt (fun t : ℝ => eval (p + t • v.2) (y (t * v.1)))
      (v.1 * eval p a + fderiv ℝ (fun x => eval x (y 0)) p v.2) 0 := by
  let l := fun t : ℝ => (t * v.1, p + t • v.2)
  let g := fun t : ℝ => v.1 * eval (p + t • v.2) (secant y a (t*v.1))
  have he : l 0 = (0,p) := by simp [l]
  have hs : ContinuousAt (fun z : Tangent => eval z.2 (secant y a z.1)) (l 0) :=
    he.symm ▸ h.base p
  have hg : ContinuousAt g 0 :=
    continuousAt_const.mul (hs.comp (show ContinuousAt l 0 by unfold l; fun_prop))
  have hv : HasDerivAt (fun t : ℝ => p + t • v.2) v.2 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v.2).const_add p
  have hp := ((smooth (y 0)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hv
  have hc := (product_zero hg).add hp
  rw [show g 0 = v.1 * eval p a by simp [g],zero_smul,add_zero] at hc
  refine hc.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change eval (p + t • v.2) (y (t*v.1)) = t * (v.1 * eval (p + t • v.2)
    (secant y a (t*v.1))) + eval (p + t • v.2) (y 0)
  rw [← mul_assoc]
  by_cases e : t*v.1 = 0
  · rw [e,zero_mul,zero_add]
  rw [secant_eval _ _ _ e,mul_div_cancel₀ _ e,sub_add_cancel]

theorem frame_derivative {b : Gauge u} {d : State} {y : Field}
    (h : Regular (leaf b d) y) (p : Point) (i : Axis) :
    let v := frame b d p i
    HasDerivAt (fun t : ℝ => eval (p + t • v.2) (y (t * v.1)))
      (eval p (eD (leaf b d) i y)) 0 := by
  dsimp only
  have he := jet_direction h.at_jet p (frame b d p i)
  cases i with
  | some i =>
    simp only [frame,zero_mul,zero_add] at he
    exact he
  | none =>
    have hl : eval p (leaf b d).U * eval p (leaf b d).N = 1 := by
      rw [← map_mul,Leaf.reverse,map_one]
    have hv : (fun i => eval p (b.shift d i)) = fun i => eval p ((leaf b d).X i) := rfl
    simp only [frame,Prod.smul_fst,Prod.smul_snd,axisTime,smul_eq_mul,mul_one,map_add,
      map_mul,map_smul,map_neg,hv,← direction_eval] at he
    simp only [eD,frame,Prod.smul_fst,Prod.smul_snd,axisTime,smul_eq_mul,mul_one,hv]
    convert he using 1
    linear_combination -(eval p (nD (leaf b d) y)) * hl

#print axioms jet_direction
#print axioms frame_derivative

end ADM.Quantum.TorusAtlas.Spacetime
