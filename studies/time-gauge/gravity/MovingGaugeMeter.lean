import MovingGaugeCurrent

/-! # Averages over the measured spatial density as bounded operators -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Slice.Pair
open scoped ComplexConjugate
variable {X Ω : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace Ω] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure Ω) {ν : Ω → Measure X} [∀ z, IsProbabilityMeasure (ν z)]

def Observable (ν : Ω → Measure X) : Prop :=
  ∀ f : C(X,ℝ), Measurable (fun z => ∫ p, f p ∂ν z)

namespace Observable
variable (h : Observable ν)

omit [MeasurableSpace Ω] [OpensMeasurableSpace X] in
private theorem bound (f : C(X,ℝ)) (z : Ω) :
    ‖((∫ p, f p ∂ν z : ℝ) : ℂ)‖ ≤ ‖f‖ := by
  rw [Complex.norm_real]
  simpa using (norm_integral_le_of_norm_le_const (μ:=ν z)
    (f:=fun p => f p) (Eventually.of_forall fun p => f.norm_coe_le_norm p))

include h in
omit [OpensMeasurableSpace X] in
private theorem mem (f : C(X,ℝ)) (x : Lp ℂ 2 μ) :
    MemLp (fun z => ((∫ p, f p ∂ν z : ℝ) : ℂ) * x z) 2 μ := by
  apply (Lp.memLp x).of_le_mul (c:=‖f‖)
    ((h f).complex_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x))
  exact Eventually.of_forall fun z => by
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (bound f z) (norm_nonneg _)

private def raw (h : Observable ν) (f : C(X,ℝ)) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun x := (h.mem μ f x).toLp _
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(h.mem μ f (x+y)).coeFn_toLp,Lp.coeFn_add x y,
      Lp.coeFn_add ((h.mem μ f x).toLp _) ((h.mem μ f y).toLp _),
      (h.mem μ f x).coeFn_toLp,(h.mem μ f y).coeFn_toLp] with z e a b c d
    simp only [e,a,b,c,d,Pi.add_apply,mul_add]
  map_smul' a x := by
    apply Lp.ext
    filter_upwards [(h.mem μ f (a • x)).coeFn_toLp,Lp.coeFn_smul a x,
      Lp.coeFn_smul a ((h.mem μ f x).toLp _),(h.mem μ f x).coeFn_toLp] with z e i j k
    simp only [e,i,j,k,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm]

private def OpOf (h : Observable ν) (f : C(X,ℝ)) : Op (Lp ℂ 2 μ) :=
  (h.raw μ f).mkContinuous ‖f‖ (by
    intro x
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(h.mem μ f x).coeFn_toLp] with z e
    change ‖(h.mem μ f x).toLp _ z‖ ≤ _
    rw [e,norm_mul]
    exact mul_le_mul_of_nonneg_right (bound f z) (norm_nonneg _))

omit [OpensMeasurableSpace X] in
private theorem rule (h : Observable ν) (f : C(X,ℝ)) :
    Reads (h.OpOf μ f) (fun z => ∫ p, f p ∂ν z) :=
  fun x => (h.mem μ f x).coeFn_toLp

private def lin (h : Observable ν) : C(X,ℝ) →ₗ[ℝ] Op (Lp ℂ 2 μ) where
  toFun := h.OpOf μ
  map_add' f g := by
    refine ContinuousLinearMap.ext fun x => Lp.ext ?_
    filter_upwards [h.rule μ (f+g) x,h.rule μ f x,h.rule μ g x,
      Lp.coeFn_add (h.OpOf μ f x) (h.OpOf μ g x)] with z e a b c
    have hi (k : C(X,ℝ)) : Integrable k (ν z) :=
      k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [ContinuousLinearMap.add_apply,e,c,Pi.add_apply,a,b,ContinuousMap.add_apply]
    rw [integral_add (hi f) (hi g),Complex.ofReal_add,add_mul]
  map_smul' a f := by
    refine ContinuousLinearMap.ext fun x => Lp.ext ?_
    filter_upwards [h.rule μ (a • f) x,h.rule μ f x,
      Lp.coeFn_smul a (h.OpOf μ f x)] with z e i j
    simp only [RingHom.id_apply,ContinuousLinearMap.smul_apply,e,j,Pi.smul_apply,i,
      ContinuousMap.smul_apply]
    rw [integral_smul,← Complex.coe_smul,smul_eq_mul,smul_eq_mul,Complex.ofReal_mul,mul_assoc]

def meter (h : Observable ν) : C(X,ℝ) →L[ℝ] Op (Lp ℂ 2 μ) :=
  (h.lin μ).mkContinuous 1 (by
    intro f
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [h.rule μ f x] with z e
    change ‖h.OpOf μ f x z‖ ≤ _
    rw [e,norm_mul]
    exact mul_le_mul_of_nonneg_right (bound f z) (norm_nonneg _))

theorem reads (h : Observable ν) (f : C(X,ℝ)) :
    Reads (h.meter μ f) (fun z => ∫ p, f p ∂ν z) := h.rule μ f

theorem self (h : Observable ν) (f : C(X,ℝ)) : IsSelfAdjoint (h.meter μ f) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪h.meter μ f x,y⟫_ℂ = ⟪x,h.meter μ f y⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.reads μ f x,h.reads μ f y] with z a b
  simp only [a,b,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

/-- A scalar transport identity yields operator covariance, including
unitary implementations with a configuration-dependent phase. -/
theorem transport (h : Observable ν) {U : Op (Lp ℂ 2 μ)} {g : Ω → Ω} {a : Ω → ℂ}
    (hu : ∀ x, ⇑(U x) =ᵐ[μ] fun z => a z * x (g z))
    (hg : Measure.QuasiMeasurePreserving g μ μ) {f k : C(X,ℝ)}
    (he : ∀ᵐ z ∂μ, ∫ p, f p ∂ν (g z) = ∫ p, k p ∂ν z) (x : Lp ℂ 2 μ) :
    U (h.meter μ f x) = h.meter μ k (U x) := by
  apply Lp.ext
  filter_upwards [hu (h.meter μ f x),hg.ae (h.reads μ f x),he,
    h.reads μ k (U x),hu x] with z h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,h₄,h₅,mul_left_comm]

end Observable
#print axioms Observable.reads
#print axioms Observable.self
#print axioms Observable.transport
end ADM.MovingGauge
