import LieCompressGuard
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Strongly continuous unitary groups and their central differences -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open scoped InnerProductSpace Matrix.Norms.L2Operator Topology
open Filter
open ContinuousLinearMap (adjoint adjoint_inner_right adjoint_inner_left)
open NormedSpace (exp)

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {I : Type} [Fintype I] [DecidableEq I] {ι : Type}

open MeasureTheory intervalIntegral

/-- No differentiability or bounded generator is required. -/
structure UnitaryGroup (U : ℝ → Op X) : Prop where
  zero : U 0 = 1
  add : ∀ t s, U (t+s) = U t * U s
  unit : ∀ t, U t ∈ unitary (Op X)
  strong : ∀ x, Continuous fun t => U t x

variable {U : ℝ → Op X}

omit [CompleteSpace X] in
private theorem map_smul_of_tower (A : Op X) (r : ℝ) (x : X) : A (r • x) = r • A x := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

theorem UnitaryGroup.star_eq_neg (h : UnitaryGroup U) (t : ℝ) :
    star (U t) = U (-t) := by
  have hi := (unitary.mem_iff.mp (h.unit t)).1
  calc
    _ = star (U t) * (U t * U (-t)) := by rw [← h.add,add_neg_cancel,h.zero,mul_one]
    _ = _ := by rw [← mul_assoc,hi,one_mul]

/-- A short moving average supplies differentiable vectors densely. -/
theorem UnitaryGroup.smooth (h : UnitaryGroup U) (x : X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y z : X, ‖y-x‖ < δ ∧ ∀ t, HasDerivAt (fun s => U s y) (U t z) t := by
  let f : ℝ → X := fun s => U s x
  let F : ℝ → X := fun s => ∫ r in (0:ℝ)..s, f r
  have hc : Continuous f := h.strong x
  have hd (s) : HasDerivAt F (f s) s :=
    integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have ha : Tendsto (fun u => u⁻¹ • F u) (𝓝[≠] (0:ℝ)) (𝓝 x) := by
    have hf : F 0 = 0 := integral_same
    have hz : f 0 = x := by simp [f,h.zero]
    simpa only [zero_add,hf,sub_zero,hz] using (hd 0).tendsto_slope_zero
  obtain ⟨u,hu⟩ := (ha.eventually (Metric.ball_mem_nhds x hδ)).exists
  refine ⟨u⁻¹ • F u,u⁻¹ • (f u-f 0),by rwa [← dist_eq_norm],?_⟩
  have hs (t) : U t (F u) = F (t+u) - F t := by
    unfold F
    rw [← (U t).intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
      integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have he : (fun r => U t (f r)) = fun r => f (t+r) :=
      funext fun r => by simp only [f,h.add,ContinuousLinearMap.mul_apply]
    rw [he,integral_comp_add_left,add_zero]
  intro t
  simp only [map_smul_of_tower,hs,map_sub,show ∀ r, U t (f r) = f (t+r) by
    intro r;simp only [f,h.add,ContinuousLinearMap.mul_apply],add_zero]
  exact (((hd (t+u)).comp_add_const t u).sub (hd t)).const_smul (u⁻¹)

def secant (U : ℝ → Op X) (s : ℝ) : Op X :=
  (-Complex.I) • ((1/2:ℝ) • (s⁻¹ • (U s - U (-s))))

theorem UnitaryGroup.secant_self (h : UnitaryGroup U) (s : ℝ) :
    IsSelfAdjoint (secant U s) := by
  rw [isSelfAdjoint_iff,secant,star_smul,star_smul,star_smul,star_sub,h.star_eq_neg,h.star_eq_neg,
    star_neg,Complex.star_def,Complex.conj_I,neg_neg,neg_neg,star_trivial,star_trivial,
    ← neg_sub (U s),smul_neg,smul_neg,smul_neg,neg_smul]

theorem UnitaryGroup.secant_commutes (h : UnitaryGroup U) (s t : ℝ) (y : X) :
    secant U s (U t y) = U t (secant U s y) := by
  simp only [secant,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    map_smul,map_smul_of_tower,map_sub,← ContinuousLinearMap.mul_apply,← h.add]
  rw [add_comm s t,add_comm (-s) t]

theorem UnitaryGroup.secant_limit (h : UnitaryGroup U) {y z : X}
    (hd : ∀ t, HasDerivAt (fun s => U s y) (U t z) t) :
    Tendsto (fun s => Complex.I • (secant U s y)) (𝓝[≠] (0:ℝ)) (𝓝 z) := by
  have hf : Tendsto (fun s : ℝ => s⁻¹ • (U s y - y)) (𝓝[≠] 0) (𝓝 z) := by
    simpa only [zero_add,h.zero,ContinuousLinearMap.one_apply] using
      (hd 0).tendsto_slope_zero
  have hn : Tendsto (fun s : ℝ => -s) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [neg_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds (s:={(0:ℝ)}ᶜ) (continuous_neg.tendsto (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using hs
  have ht := (hf.add (hf.comp hn)).const_smul (1/2:ℝ)
  rw [show (1/2:ℝ) • (z+z) = z by module] at ht
  refine ht.congr' (Eventually.of_forall fun s => ?_)
  dsimp only [Function.comp_apply]
  rw [secant,ContinuousLinearMap.smul_apply,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply]
  simp only [inv_neg,neg_smul,← sub_eq_add_neg,← smul_sub,
    sub_sub_sub_cancel_right]

#print axioms UnitaryGroup
#print axioms UnitaryGroup.star_eq_neg
#print axioms UnitaryGroup.smooth
#print axioms secant
#print axioms UnitaryGroup.secant_self
#print axioms UnitaryGroup.secant_commutes
#print axioms UnitaryGroup.secant_limit
end ADM.Quantum.LieCompress
