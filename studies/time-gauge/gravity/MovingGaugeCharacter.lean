import MovingGaugeGenerator

/-! # A bounded local measurement of a transported Jacobian -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open Slice Slice.GroupLaw Slice.Pair
open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : ℝ → Op E} {T a : Op E} {x y : E} {τ : ℝ}

/-- If L is the positive density of a recovered reference volume, T is
multiplication by L/(1+L). For a flow fixing the point with Jacobian
exp(τt), the pullback law for T is precisely this bounded identity. -/
def Character (U : ℝ → Op E) (T : Op E) (τ : ℝ) : Prop :=
  ∀ (t : ℝ) (v : E), U t (T v) = T (U t v) +
    (Real.exp (τ*t) - 1) • T (U t (v - T v))

theorem logistic {L b : ℝ} (hl : 0 < L) (hb : 0 < b) :
    L / (1+L) = (L/b) / (1+L/b) + (b-1) * ((L/b) / (1+L/b)) * (1-L/(1+L)) := by
  have h : 1+L/b ≠ 0 := by positivity
  field_simp
  ring

private theorem exp_smul {Z : ℝ → E} (hc : ContinuousAt Z 0) (τ : ℝ) :
    HasDerivAt (fun t => (Real.exp (τ*t)-1) • Z t) (τ • Z 0) 0 := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (τ*t)-1) τ 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul τ).exp.sub_const 1)
  refine hasDerivAt_iff_tendsto_slope_zero.mpr ?_
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hd).smul
    (hc.tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [zero_add,mul_zero,Real.exp_zero,sub_self,sub_zero,smul_eq_mul,
    zero_smul,smul_smul] using ht

/-- The bounded measurement preserves the exact differentiable domain. -/
theorem Character.deriv (h : Character U T τ) (hu : GroupLaw U)
    (hx : HasDerivAt (fun t => U t x) y 0) :
    HasDerivAt (fun t => U t (T x)) (T y + τ • T (x - T x)) 0 := by
  have hc : Continuous (fun t => T (U t (x - T x))) :=
    T.continuous.comp (hu.joint.comp (continuous_id.prodMk continuous_const))
  have hd := exp_smul hc.continuousAt τ
  rw [hu.zero,ContinuousLinearMap.one_apply] at hd
  have hw := ((T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hx).add hd
  exact hw.congr_of_eventuallyEq (Eventually.of_forall fun t => h t x)

/-- The commutator is evaluated without an unbounded observable. -/
theorem Character.graph (h : Character U T τ) (hu : GroupLaw U) (v : ↥(domain U)) :
    ∃ w : ↥(domain U), w.val = T v.val ∧
      velocity U w = T (velocity U v) + τ • T (v.val - T v.val) := by
  have hd := h.deriv hu (domain_deriv v)
  exact ⟨⟨_,⟨_,hd⟩⟩,rfl,hd.deriv⟩

#print axioms logistic
#print axioms Character.deriv
#print axioms Character.graph
end ADM.MovingGauge
