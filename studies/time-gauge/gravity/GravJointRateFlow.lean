import GravJointRateScale

/-! # Strong continuity and the derivative on all separated states -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rate
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae evolution evolution_ae factor corrected)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

open HalfFock.Dilation (physicalCore physicalGraph physical_generator)

def attach (y : Weighted) : Weighted →L[ℂ] Space :=
  (ContinuousLinearMap.toSpanSingleton ℂ y).compLpL 2 μ

theorem attach_apply (y x : Weighted) : attach y x = tensor x y := rfl

theorem scale_continuous_polynomial (p : GravStationary.Bivariate) :
    Continuous (fun s => scale s (J p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n f =>
    simp only [J_monomial,scale_tensor]
    exact (attach (WJ (X^n))).continuous.comp (HalfFock.Dilation.evolution_continuous (WJ f))

theorem scale_continuous (v : Space) : Continuous (fun s => scale s v) := by
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp (J_dense v)
  have h : TendstoUniformly (fun n s => scale s (a n)) (fun s => scale s v) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
    filter_upwards [Metric.tendsto_nhds.mp ht ε he] with n hn s
    rwa [(scale s).isometry.dist_eq,dist_comm]
  apply h.continuous
  refine Eventually.of_forall fun n => ?_
  obtain ⟨p,hp⟩ := ha n
  rw [← hp]
  exact scale_continuous_polynomial p

/-- Metric dilation parameter. Positive s acts by argument dilation and
moves the observed log variance to the left by 3s/2. -/
def evolve (s : ℝ) : Space ≃ₗᵢ[ℂ] Space := scale ((3/2)*s)

theorem evolve_zero (v : Space) : evolve 0 v = v := by
  rw [evolve,mul_zero,scale_zero]

theorem evolve_add (s t : ℝ) (v : Space) :
    evolve s (evolve t v) = evolve (s+t) v := by
  rw [evolve,evolve,evolve,scale_add,mul_add]

theorem evolve_tensor (s : ℝ) (x y : Weighted) :
    evolve s (tensor x y) = tensor (evolution ((3/2)*s) x) y :=
  scale_tensor _ x y

theorem evolve_continuous (v : Space) : Continuous (fun s => evolve s v) :=
  (scale_continuous v).comp (continuous_const.mul continuous_id)

theorem joint_continuous : Continuous (fun v : Space × ℝ => evolve v.2 v.1) := by
  rw [continuous_iff_continuousAt]
  intro v
  refine ((evolve_continuous v.1).comp continuous_snd |>.tendsto v).congr_dist ?_
  simp only [Function.comp_apply,Isometry.dist_eq (LinearIsometryEquiv.isometry _)]
  simpa only [dist_self] using
    ((continuous_const (y:=v.1)).dist continuous_fst).tendsto v

theorem tensor_derivative (x y z : Weighted) (h : (x,y) ∈ physicalGraph (3/2)) :
    HasDerivAt (fun s => evolve s (tensor x z)) (Complex.I • tensor y z) 0 := by
  have d := (physical_generator (c:=3/2) (by norm_num) x y).mp h
  have e := ((attach z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 d
  change HasDerivAt (fun s => attach z (evolution ((3/2)*s) x)) (attach z (Complex.I • y)) 0 at e
  simp only [map_smul,attach_apply] at e
  simpa only [evolve_tensor] using e

/-- Every bounded operator acting on the inner Chern coordinate intertwines
the variance dilation, on the full Hilbert space. -/
theorem scale_inner (s : ℝ) (B : Weighted →L[ℂ] Weighted) (v : Space) :
    scale s (B.compLpL 2 μ v) = B.compLpL 2 μ (scale s v) := by
  apply Lp.ext
  filter_upwards [scale_ae s (B.compLpL 2 μ v),scaled_ae s (B.coeFn_compLpL v),
    B.coeFn_compLpL (scale s v),scale_ae s v] with t a b c d
  rw [a,b,c,d,map_smul]

#print axioms scale_continuous
#print axioms evolve_add
#print axioms joint_continuous
#print axioms tensor_derivative
#print axioms scale_inner
end ADM.Quantum.GravJoint.Rate
