import Courses
import Stirring
import Meanbound
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/- **How a body with a bounded energy changes along the course of the light.** The state of the body at the light `z` is `x z`. `own v` is the operator that stands for the state `v`, without its phase. Along a course this operator changes by the energy `h` of the body, by the force of the light, and by a rest (`own_moves`). `drift` compares it over a time with any operator that is added up from other rates. -/
namespace Bodycourse
open MeasureTheory ContinuousLinearMap Filter Topology
open scoped InnerProductSpace ComplexConjugate
open OneTime (turn turn_norm)
open Friedmann (step step_at)
open Standstill (acts)
open Courses Meanbound

variable {Ω : Type*} [MeasurableSpace Ω] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The energy `h` is behind the law `R` of the body.** -/
def Law (R : ℝ → W ≃ₗᵢ[ℂ] W) (h : W →L[ℂ] W) : Prop := ∀ v t, HasDerivAt (fun t => R t v) (-Complex.I • h (R t v)) t

/-- The rate of a state that is seen from the law `R`. -/
theorem law_apply {R : ℝ → W ≃ₗᵢ[ℂ] W} {h : W →L[ℂ] W} (law : Law R h) {w : ℝ → W} {w' : W} {t : ℝ} (hw : HasDerivAt w w' t) : HasDerivAt (fun s => R s (w s)) (-Complex.I • h (R t (w t)) + R t w') t := by
  have d2 : HasDerivAt (fun s => R s (w s - w t)) (R t w') t := by
    rw [hasDerivAt_iff_isLittleO] at hw ⊢
    have a : (fun s => R s (w s - w t - (s - t) • w')) =o[𝓝 t] fun s => s - t :=
      Asymptotics.isLittleO_norm_left.mp ((Asymptotics.isLittleO_norm_left.mpr hw).congr_left fun s => by rw [LinearIsometryEquiv.norm_map])
    have c : (fun s => R s w' - R t w') =o[𝓝 t] fun _ => (1 : ℝ) := (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr (law w' t).continuousAt)
    have b : (fun s => (s - t) • (R s w' - R t w')) =o[𝓝 t] fun s => s - t :=
      ((Asymptotics.isBigO_refl (fun s : ℝ => s - t) (𝓝 t)).smul_isLittleO c).congr_right fun s => by rw [smul_eq_mul, mul_one]
    refine (a.add b).congr_left fun s => ?_
    simp only [map_sub, sub_self, map_zero, sub_zero, ← Complex.coe_smul, map_smul, smul_sub]
    abel
  have e : (fun s => R s (w s)) = fun s => R s (w t) + R s (w s - w t) := funext fun s => by rw [map_sub]; abel
  rw [e]
  exact (law (w t) t).add d2

theorem step_small (u v : W) : ‖step u v‖ ≤ ‖u‖ * ‖v‖ := opNorm_le_bound _ (by positivity) fun w => by
  rw [step_at, norm_smul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (norm_inner_le_norm u w) (norm_nonneg v)

theorem step_smul_left (c : ℂ) (u v : W) : step (c • u) v = conj c • step u v := ContinuousLinearMap.ext fun w => by
  rw [ContinuousLinearMap.smul_apply, step_at, step_at, inner_smul_left, mul_smul]

theorem step_smul_right (c : ℂ) (u v : W) : step u (c • v) = c • step u v := ContinuousLinearMap.ext fun w => by
  rw [ContinuousLinearMap.smul_apply, step_at, step_at, smul_comm]

theorem step_add_left (u u' v : W) : step (u + u') v = step u v + step u' v := ContinuousLinearMap.ext fun w => by
  rw [ContinuousLinearMap.add_apply, step_at, step_at, step_at, inner_add_left, add_smul]

theorem step_add_right (u v v' : W) : step u (v + v') = step u v + step u v' := ContinuousLinearMap.ext fun w => by
  rw [ContinuousLinearMap.add_apply, step_at, step_at, step_at, smul_add]

theorem step_bilinear : IsBoundedBilinearMap ℝ fun p : W × W => step p.1 p.2 where
  add_left := step_add_left
  smul_left := fun c u v => by
    show step (c • u) v = c • step u v
    rw [← Complex.coe_smul, step_smul_left, Complex.conj_ofReal, Complex.coe_smul]
  add_right := step_add_right
  smul_right := fun c u v => by
    show step u (c • v) = c • step u v
    rw [← Complex.coe_smul, step_smul_right, Complex.coe_smul]
  bound := ⟨1, one_pos, fun u v => by rw [one_mul]; exact step_small u v⟩

theorem step_moves {a b : ℝ → W} {a' b' : W} {t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) : HasDerivAt (fun s => step (a s) (b s)) (step (a t) b' + step a' (b t)) t := by
  have k := HasFDerivAt.comp (g := fun p : W × W => step p.1 p.2) t (step_bilinear.hasFDerivAt (a t, b t)) (ha.hasFDerivAt.prodMk hb.hasFDerivAt)
  have k' : HasDerivAt (fun s => step (a s) (b s)) _ t := k.hasDerivAt
  refine k'.congr_deriv ?_
  show step (a t) ((1 : ℝ) • b') + step ((1 : ℝ) • a') (b t) = _
  rw [one_smul, one_smul]

theorem step_turn {c : ℂ} (one : ‖c‖ = 1) (u v : W) : step (c • u) (c • v) = step u v := by
  rw [step_smul_left, step_smul_right, smul_smul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, one]
  simp

/-- **The operator that stands for the state `v`.** It does not see the phase of `v`. -/
noncomputable def own (v : W) : W →L[ℂ] W := step v v

theorem own_turn {c : ℂ} (one : ‖c‖ = 1) (v : W) : own (c • v) = own v := step_turn one v v

theorem own_small (v : W) : ‖own v‖ ≤ ‖v‖ ^ 2 := (step_small v v).trans_eq (sq ‖v‖).symm

theorem own_flows : Continuous (own : W → W →L[ℂ] W) := step_bilinear.continuous.comp (continuous_id.prodMk continuous_id)

theorem acts_small (A B : W →L[ℂ] W) : ‖acts A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  have a := opNorm_comp_le A B
  have b := opNorm_comp_le B A
  calc ‖acts A B‖ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add a b
    _ = 2 * ‖A‖ * ‖B‖ := by ring

variable [CompleteSpace W]

theorem acts_own {A : W →L[ℂ] W} (self : adjoint A = A) (v : W) : acts A (own v) = step v (A v) - step (A v) v := ContinuousLinearMap.ext fun w => by
  simp only [acts, own, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, step_at, map_smul]
  rw [← adjoint_inner_left, self]

/-- **The state of the body changes along the course of the light** by its energy, by the force of the light, and by the rest. -/
theorem own_moves {μ : Measure Ω} {τ : ℝ → Ω → Ω} {R : ℝ → W ≃ₗᵢ[ℂ] W} {F : Ω → W →L[ℂ] W} {x r : Ω → W} {E g : ℝ} {h : W →L[ℂ] W} (C : Course μ τ R F x r E g) (law : Law R h) (self : adjoint h = h) (z : Ω) (t : ℝ) :
    HasDerivAt (fun u => own (x (τ u z))) (-Complex.I • acts (h + F (τ t z)) (own (x (τ t z))) + (Complex.I • step (r (τ t z)) (x (τ t z)) - Complex.I • step (x (τ t z)) (r (τ t z)))) t := by
  have one : ∀ u, ‖turn (-E * u)‖ = 1 := fun u => turn_norm _
  have k := law_apply law (C.moves z t)
  simp only [LinearIsometryEquiv.apply_symm_apply, map_smul] at k
  have k' : HasDerivAt (fun s => along τ x E z s) (turn (-E * t) • (-Complex.I • (h (x (τ t z)) + F (τ t z) (x (τ t z)) + r (τ t z)))) t := k.congr_deriv (by
    simp only [along, map_smul]
    module)
  have e : (fun u => own (x (τ u z))) = fun u => step (along τ x E z u) (along τ x E z u) := funext fun u => (own_turn (one u) _).symm
  have sA : adjoint (h + F (τ t z)) = h + F (τ t z) := by rw [map_add, self, C.sym]
  rw [e]
  refine (step_moves k' k').congr_deriv ?_
  rw [acts_own sA, along, step_turn (one t), step_turn (one t)]
  simp only [step_smul_left, step_smul_right, step_add_left, step_add_right, ContinuousLinearMap.add_apply, map_neg, Complex.conj_I]
  module

#print axioms law_apply
#print axioms step_small
#print axioms step_smul_left
#print axioms step_smul_right
#print axioms step_add_left
#print axioms step_add_right
#print axioms step_bilinear
#print axioms step_moves
#print axioms step_turn
#print axioms own_turn
#print axioms own_small
#print axioms own_flows
#print axioms acts_small
#print axioms acts_own
#print axioms own_moves
end Bodycourse
