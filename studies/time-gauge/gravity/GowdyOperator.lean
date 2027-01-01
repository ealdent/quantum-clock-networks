import GowdyOperatorGrowth
import GowdyOperatorUniversal

/-!
# Renormalized changes of the spatial mean in the paired physical space
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Renorm Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

/-- Center the sharp frequency cutoff in the given unit test state. -/
def gammaFluct (s t : ℝ) (n : ℕ) (x : test) :=
  truncRate s t n x - ⟪x.val,truncRate s t n x⟫_ℂ • x.val

theorem gammaFluct_eq (s t : ℝ) (n : ℕ) (x : test) :
    gammaFluct s t n x = period⁻¹ • fluct s t n x := by
  rw [gammaFluct,truncRate,LinearMap.smul_apply,inner_smul_right,mul_smul,← smul_sub]
  rfl

variable {s a t : ℝ}

/-- A state-dependent finite change in the first modes affects the eventual
variance by a constant offset only. -/
theorem gamma_offset (s t : ℝ) {x : test} (hx : ‖x.val‖ = 1) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ‖gammaFluct s t n x‖^2 = ‖centeredCut s t n‖^2 + C := by
  obtain ⟨C,hC⟩ := eventual_difference s t hx
  refine ⟨C / Back.period^2,?_⟩
  filter_upwards [hC] with n hn
  rw [gammaFluct_eq,norm_smul,norm_inv,period_norm,mul_pow,hn,centeredCut_variance]
  ring

/-- The variance per positive frequency identifies the area on the dense
physical test space. This is a statement about quantum second moments. -/
theorem gamma_universal (hs : 0 < s) (ht : 0 < t) {x : test} (hx : ‖x.val‖ = 1) :
    Tendsto (fun n => ‖gammaFluct s t n x‖^2 / n) atTop (𝓝 (1/(16 * Real.pi^2 * t^2))) := by
  obtain ⟨C,hC⟩ := gamma_offset s t hx
  have hc : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (centeredCut_rate hs ht).add hc
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hC] with n hn
  rw [hn,add_div]

theorem area_identified {s' t' : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hs' : 0 < s') (ht' : 0 < t') {x y : test} (hx : ‖x.val‖ = 1) (hy : ‖y.val‖ = 1)
    (h : ∀ᶠ n in atTop, ‖gammaFluct s t n x‖^2 = ‖gammaFluct s' t' n y‖^2) : t = t' := by
  have he : 1/(16 * Real.pi^2 * t^2) = 1/(16 * Real.pi^2 * t'^2) :=
    tendsto_nhds_unique (gamma_universal hs ht hx) ((gamma_universal hs' ht' hy).congr'
      (h.mono (fun _ hn => by dsimp only; rw [hn])))
  rw [one_div,one_div,inv_inj] at he
  exact (sq_eq_sq₀ ht.le ht'.le).mp (mul_left_cancel₀
    (by positivity : 16 * Real.pi^2 ≠ 0) he)

theorem physical_observable (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    let G := (accumulated hs ha ht).metricMean
    IsClosed (G.graph : Set (fixed × fixed)) ∧ Dense (G.domain : Set fixed) ∧
    (∀ x y : G.domain, ⟪x.val,G y⟫_ℂ = ⟪G x,y.val⟫_ℂ) ∧
    Physical.vacuum ≠ 0 ∧ (Physical.vacuum,gammaVacuum s a t) ∈ G.graph ∧
    Dense (test : Set fixed) ∧
    ∀ x : test, (x.val,gammaChange s a t x) ∈ G.graph ∧
      Tendsto (fun n => truncChange s a t n x) atTop (𝓝 (gammaChange s a t x)) ∧
      ContinuousAt (fun z : ℝ × ℝ => gammaChange s z.1 z.2 x) (a,t) := by
  let A := accumulated hs ha ht
  refine ⟨A.metric_closed,A.metric_dense,A.metric_symmetric,vacuum_ne_zero,?_,
    test_dense,fun x => ⟨gamma_agrees hs ha ht x,truncChange_limit hs ha ht x,
      gamma_joint hs ha ht x⟩⟩
  have h := A.metricMean.mem_graph ⟨Physical.vacuum,A.vacuum_mem⟩
  rw [gamma_vacuum hs ha ht] at h
  exact h

theorem instantaneous_obstruction (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x : test) (hx : x ≠ 0) :
    (∀ y : test, Tendsto (fun n => ⟪y.val,truncRate s t n x⟫_ℂ) atTop
      (𝓝 (gammaRate s a t y x))) ∧
    (∀ y : test, HasDerivAt (fun u => ⟪y.val,gammaChange s a u x⟫_ℂ) (gammaRate s a t y x) t) ∧
    (¬∃ v : fixed, ∀ y : test, ⟪y.val,v⟫_ℂ = gammaRate s a t y x) ∧
    ¬DifferentiableAt ℝ (fun u => gammaChange s a u x) t :=
  ⟨fun y => truncRate_limit hs ha ht y x,fun y => gamma_deriv hs ha ht y x,
    fun h => hx ((gamma_representable_iff hs ha ht x).mp h),gamma_not_differentiable hs ha ht hx⟩

theorem metric_unbounded (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hne : t ≠ a) :
    let G := (accumulated hs ha ht).metricMean
    ¬∃ C : ℝ, 0 ≤ C ∧ ∀ x : G.domain, ‖G x‖ ≤ C * ‖x.val‖ := by
  dsimp only
  let G := (accumulated hs ha ht).metricMean
  rintro ⟨C,hC,h⟩
  refine unbounded hs ha ht hne ⟨C,hC,fun x => ?_⟩
  obtain ⟨v,hv,e⟩ := G.mem_graph_iff.mp (gamma_agrees hs ha ht x)
  change v.val = x.val at hv
  change G v = gammaChange s a t x at e
  rw [←hv,←e]
  exact h v

theorem no_bounded_extension (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hne : t ≠ a) :
    ¬∃ L : fixed →L[ℂ] fixed, ∀ x : test, L x.val = gammaChange s a t x := by
  rintro ⟨L,hL⟩
  refine unbounded hs ha ht hne ⟨‖L‖,L.opNorm_nonneg,fun x => ?_⟩
  rw [←hL]
  exact L.le_opNorm _

#print axioms metric_unbounded
#print axioms no_bounded_extension
#print axioms gamma_offset
#print axioms gamma_universal
#print axioms area_identified
#print axioms physical_observable
#print axioms instantaneous_obstruction
end ADM.Gowdy.Operator
