import Paired
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/- From energies of single universes to an energy of quantum states. The only thing asked of the translation is that it turns an energy that is never negative into one that is never negative.
   Translations with coherent states do that. -/
namespace Positive
open Complex Set Filter Topology Sinks Beside Upheld Paired
open scoped InnerProductSpace BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Z : Type*} [TopologicalSpace Z]

/-- A translation of quantities of a classical system, whose states are the points of `Z`, into operators. -/
structure Rule (Q : (Z →ᵇ ℝ) →L[ℝ] (E →L[ℂ] E)) : Prop where
  sym : ∀ b x y, ⟪Q b x, y⟫_ℂ = ⟪x, Q b y⟫_ℂ
  pos : ∀ b : Z →ᵇ ℝ, (∀ z, 0 ≤ b z) → ∀ x, 0 ≤ (⟪x, Q b x⟫_ℂ).re

/-- Inequalities between classical quantities hold for the operators too. -/
theorem Rule.mono {Q : (Z →ᵇ ℝ) →L[ℝ] (E →L[ℂ] E)} (h : Rule Q) {b c : Z →ᵇ ℝ} (le : ∀ z, b z ≤ c z) (x : E) : (⟪x, Q b x⟫_ℂ).re ≤ (⟪x, Q c x⟫_ℂ).re := by
  have := h.pos (c - b) (fun z => by simpa using le z) x
  rw [map_sub, ContinuousLinearMap.sub_apply, inner_sub_right, sub_re] at this
  linarith

/-- **The two properties of the classical energy carry over.** If the energy of every single universe is at least `-m` and thins out with the volume, then the quantum energy has the property that the main theorem needs.
    The translation of the number 1 may be at most the operator 1. -/
theorem carries_over {Q : (Z →ᵇ ℝ) →L[ℝ] (E →L[ℂ] E)} (h : Rule Q) (unit : ∀ x, (⟪x, Q 1 x⟫_ℂ).re ≤ ‖x‖ ^ 2) {k k' : ℝ → Z →ᵇ ℝ} {q m a : ℝ} (a0 : 0 < a) (q0 : 1 / 2 < q) (m0 : 0 ≤ m) (half : m ≤ 1 / 2)
    (der : ∀ v, a ≤ v → HasDerivAt k (k' v) v) (low : ∀ v, a ≤ v → ∀ z, -(m * (a / v) ^ q) ≤ k v z) (falls : ∀ v, a ≤ v → ∀ z, k' v z ≤ -(q / v) * k v z) :
    Holds (fun v => Q (k v)) (fun v => Q (k' v)) q (‖Q (k a)‖ + 1) m a where
  a0 := a0
  q0 := q0
  M0 := by positivity
  m0 := m0
  half := half
  less := by linarith [norm_nonneg (Q (k a))]
  sym := fun v _ x y => h.sym _ x y
  low := fun v hv x => by
    have c0 : 0 ≤ m * (a / v) ^ q := mul_nonneg m0 (Real.rpow_nonneg (div_nonneg a0.le (a0.le.trans hv)) q)
    have := h.mono (b := (-(m * (a / v) ^ q)) • 1) (c := k v) (fun z => by simpa using low v hv z) x
    refine le_trans ?_ this
    rw [map_smul, ContinuousLinearMap.smul_apply, ← Complex.coe_smul, inner_smul_right, re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left (unit x) c0
    linarith
  der := fun v hv => Q.hasFDerivAt.comp_hasDerivAt v (der v hv)
  falls := fun v hv x => by
    have := h.mono (b := k' v) (c := (-(q / v)) • k v) (fun z => by simpa using falls v hv z) x
    refine this.trans (le_of_eq ?_)
    rw [map_smul, ContinuousLinearMap.smul_apply, ← Complex.coe_smul, inner_smul_right, re_ofReal_mul]
  start := by simp

/-- The operator that asks whether a state is `e`. -/
noncomputable def ask (e : E) : E →L[ℂ] E := (innerSL ℂ e).smulRight e

theorem ask_apply (e x : E) : ask e x = ⟪e, x⟫_ℂ • e := rfl

theorem ask_le (e : E) : ‖ask e‖ ≤ ‖e‖ ^ 2 := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
  rw [ask_apply, norm_smul]
  calc _ ≤ ‖e‖ * ‖x‖ * ‖e‖ := by gcongr; exact norm_inner_le_norm _ _
    _ = _ := by ring

theorem ask_cont : Continuous (ask : E → E →L[ℂ] E) := by
  have h : Continuous fun e : E => ((ContinuousLinearMap.smulRightL ℂ E E) (innerSL ℂ e)) e := by fun_prop
  exact h

open MeasureTheory in
/-- **Coherent states give such a rule.** Give each classical state `z` a quantum state `e z`, and add up the values of the classical quantity times the questions whether the state is `e z`. -/
theorem coherent [MeasurableSpace Z] [OpensMeasurableSpace Z] [SecondCountableTopology Z] [CompleteSpace E] (μ : Measure Z) [IsFiniteMeasure μ] {e : Z → E} (he : Continuous e) {C : ℝ} (hC : ∀ z, ‖e z‖ ≤ C) :
    ∃ Q : (Z →ᵇ ℝ) →L[ℝ] (E →L[ℂ] E), Rule Q ∧ ∀ b, Q b = ∫ z, b z • ask (e z) ∂μ := by
  have bound : ∀ b : Z →ᵇ ℝ, ∀ z, ‖b z • ask (e z)‖ ≤ ‖b‖ * C ^ 2 := fun b z => by
    rw [norm_smul]
    gcongr
    · exact b.norm_coe_le_norm z
    · exact (ask_le _).trans (by gcongr; exact hC z)
  have int : ∀ b : Z →ᵇ ℝ, Integrable (fun z => b z • ask (e z)) μ := fun b =>
    Integrable.of_bound ((b.continuous.smul (ask_cont.comp he)).aestronglyMeasurable) (‖b‖ * C ^ 2) (Eventually.of_forall (bound b))
  let Q₀ : (Z →ᵇ ℝ) →ₗ[ℝ] (E →L[ℂ] E) :=
    { toFun := fun b => ∫ z, b z • ask (e z) ∂μ
      map_add' := fun b c => by
        rw [← integral_add (int b) (int c)]
        congr 1; funext z; simp [add_smul]
      map_smul' := fun r b => by
        rw [RingHom.id_apply, ← integral_smul]
        congr 1; funext z; simp [mul_smul] }
  let Q : (Z →ᵇ ℝ) →L[ℝ] (E →L[ℂ] E) := Q₀.mkContinuous (C ^ 2 * μ.real univ) fun b => by
    calc ‖∫ z, b z • ask (e z) ∂μ‖ ≤ (‖b‖ * C ^ 2) * μ.real univ := norm_integral_le_of_norm_le_const (Eventually.of_forall (bound b))
      _ = _ := by ring
  have val : ∀ b x y, ⟪x, Q b y⟫_ℂ = ∫ z, (b z : ℂ) * ((starRingEnd ℂ) ⟪e z, x⟫_ℂ * ⟪e z, y⟫_ℂ) ∂μ := fun b x y => by
    let ev : (E →L[ℂ] E) →L[ℂ] ℂ := (innerSL ℂ x) ∘L (ContinuousLinearMap.apply ℂ E y)
    have h := ev.integral_comp_comm (int b)
    refine h.symm.trans ?_
    congr 1; funext z
    show ⟪x, (b z • ask (e z)) y⟫_ℂ = _
    rw [ContinuousLinearMap.smul_apply, ask_apply, ← Complex.coe_smul, inner_smul_right, inner_smul_right, inner_conj_symm]
    ring
  refine ⟨Q, ⟨fun b x y => ?_, fun b hb x => ?_⟩, fun b => rfl⟩
  · rw [← inner_conj_symm, val, val, ← integral_conj]
    congr 1; funext z
    simp only [map_mul, conj_ofReal, conj_conj]
    ring
  · rw [val]
    have e1 : (fun z => (b z : ℂ) * ((starRingEnd ℂ) ⟪e z, x⟫_ℂ * ⟪e z, x⟫_ℂ)) = fun z => ((b z * ‖⟪e z, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      funext z
      rw [mul_comm ((starRingEnd ℂ) _), mul_conj, normSq_eq_norm_sq]
      push_cast; rfl
    rw [e1, integral_complex_ofReal, ofReal_re]
    exact integral_nonneg fun z => mul_nonneg (hb z) (by positivity)

end Positive

#print axioms Positive.Rule.mono
#print axioms Positive.carries_over
#print axioms Positive.coherent
