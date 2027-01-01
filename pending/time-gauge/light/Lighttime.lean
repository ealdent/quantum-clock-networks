import Lightclock
import Coursetime

/- **Schrödinger's equation out of a state without time, for every light.** `Φ` is any solution of the equation without time for matter and light, with the true strength of the interaction. The light has any finite number of waves that act on the matter, and no largest number of quanta. The matter has any law of its own. If one asks the waves for amplitude and phase, then there is for each answer `z` a state of the matter, `seen Φ z`. **Along the course of the light these states obey Schrödinger's equation in the classical light, up to an error whose mean square is at most `(g t) ^ 2`** (`light_time`). `g ^ 2` is the sum of the squares of the strengths with which single quanta act. The error does not depend on the number of waves, on the number of quanta, or on the state. -/
namespace Lighttime
open MeasureTheory Filter Topology OneTime Portrait Asklight Courses Lightclock Coursetime ContinuousLinearMap
open Inlight (Evolves)
open scoped InnerProductSpace ComplexConjugate

variable {κ : Type*} [Fintype κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [Fintype κ] in
/-- The course of the light depends continuously on the time and on the first state together. -/
theorem turned_both (f : κ → ℝ) : Continuous fun p : ℝ × (κ → ℂ) => turned f p.1 p.2 := by
  unfold turned turn
  fun_prop

/-- Along the course of the light the classical force changes continuously. -/
theorem push_cont (A : κ → W →L[ℂ] W) (f : κ → ℝ) (z : κ → ℂ) : Continuous fun t => push A (turned f t z) := by
  unfold push turned turn
  fun_prop

/-- **In every classical light the matter has an exact law.** -/
theorem classical {R : ℝ → W ≃ₗᵢ[ℂ] W} (cont : ∀ x, Continuous fun t => R t x) (A : κ → W →L[ℂ] W) (f : κ → ℝ) (z : κ → ℂ) : ∃ M : ℝ → W ≃ₗᵢ[ℂ] W, Evolves R M fun t => push A (turned f t z) :=
  Lawstands.exists_law cont (fun _ => push_sym A _) fun _ => (push_cont A f z).clm_apply continuous_const

instance : SFinite (area κ) := by unfold area; infer_instance

variable [DecidableEq κ]

/-- **Time out of a state without time.** For every solution `Φ` there are the laws `M z` of the matter in the classical light that begins at `z`. The state of the matter that is found at the light `turned f t z` is, up to the turning of its phase, the state into which the law `M z` changes the state found at `z` in the time `t`. The mean square of the error is at most `(g t) ^ 2`. -/
theorem light_time {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} (cont : ∀ x, Continuous fun t => R t x) (start : ∀ v, R 0 v = v) {A : κ → W →L[ℂ] W} {E g : ℝ} {Φ : (κ →₀ ℕ) → W} (hΦ : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (h : Timeless f R A E Φ) (hg : ∑ k, ‖A k‖ ^ 2 ≤ g ^ 2) :
    ∃ M : (κ → ℂ) → ℝ → W ≃ₗᵢ[ℂ] W, (∀ z, Evolves R (M z) fun t => push A (turned f t z)) ∧ ∀ t, 0 ≤ t → ∃ b : (κ → ℂ) → ℝ, Integrable b (area κ) ∧ (∀ᵐ z ∂(area κ), ‖turn (-E * t) • seen Φ (turned f t z) - M z t (seen Φ z)‖ ^ 2 ≤ b z) ∧ ∫ z, b z ∂(area κ) ≤ (g * t) ^ 2 := by
  choose M hM using classical cont A f
  exact ⟨M, hM, fun t t0 => near (light_course hΦ h hg) (turned_both f).measurable start hM t0⟩

/-- What is observed of the matter, over all answers, at any time of the course, is what the whole state shows. -/
theorem light_shows {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A : κ → W →L[ℂ] W} {E g : ℝ} {Φ : (κ →₀ ℕ) → W} (hΦ : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (h : Timeless f R A E Φ) (hg : ∑ k, ‖A k‖ ^ 2 ≤ g ^ 2) (B : W →L[ℂ] W) (t : ℝ) :
    HasSum (fun n => ⟪Φ n, B (Φ n)⟫_ℂ) (∫ z, ⟪along (turned f) (seen Φ) E z t, B (along (turned f) (seen Φ) E z t)⟫_ℂ ∂(area κ)) := by
  rw [(light_course hΦ h hg).shows B t]
  exact seen_shows hΦ.summable B

/-- **How strong the classical force is.** Its mean square in the states that are found differs from that of the true interaction in the whole state only by the rest: the two roots differ by at most `g`. So if the interaction is much stronger than single quanta, the classical force is so too. -/
theorem force (A : κ → W →L[ℂ] W) {g : ℝ} (g0 : 0 ≤ g) {Φ : (κ →₀ ℕ) → W} (hΦ : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (hg : ∑ k, ‖A k‖ ^ 2 ≤ g ^ 2) (s : Summable fun n => ‖acts A Φ n‖ ^ 2) :
    Integrable (fun z => ‖push A z (seen Φ z)‖ ^ 2) (area κ) ∧ |√(∫ z, ‖push A z (seen Φ z)‖ ^ 2 ∂(area κ)) - √(∑' n, ‖acts A Φ n‖ ^ 2)| ≤ g := by
  have hr := rest_norm A hΦ.summable
  have rg : ∫ z, ‖rest A Φ z‖ ^ 2 ∂(area κ) ≤ g ^ 2 := (rest_le A hΦ.summable).trans (by rw [hΦ.tsum_eq, mul_one]; exact hg)
  have e := seen_norm s
  have same : ∀ z, seen (acts A Φ) z = push A z (seen Φ z) + rest A Φ z := fun z => (seen_sum s z).unique (acts_seen A hΦ.summable z)
  have pu : (fun z => push A z (seen Φ z)) = seen (acts A Φ) - rest A Φ := funext fun z => by simp [same z]
  have mp : MemLp (fun z => push A z (seen Φ z)) 2 (area κ) := by rw [pu]; exact e.1.sub hr.1
  have size : ∀ {u : (κ → ℂ) → W} (hu : MemLp u 2 (area κ)), √(∫ z, ‖u z‖ ^ 2 ∂(area κ)) = ‖hu.toLp u‖ := fun {u} hu => by
    rw [Real.sqrt_eq_iff_mul_self_eq (integral_nonneg fun _ => sq_nonneg _) (norm_nonneg _), ← sq, ← @inner_self_eq_norm_sq ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with z hz
    rw [hz, inner_self_eq_norm_sq]
  refine ⟨mp.norm.integrable_sq, ?_⟩
  rw [← e.2, size mp, size e.1]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have d : mp.toLp _ - e.1.toLp _ = -(hr.1.toLp _) := by
    rw [← MemLp.toLp_sub, ← MemLp.toLp_neg]
    refine (MemLp.toLp_eq_toLp_iff _ _).mpr (Eventually.of_forall fun z => ?_)
    simp [same z]
  rw [d, norm_neg, ← size hr.1]
  exact Real.sqrt_le_iff.mpr ⟨g0, rg⟩

#print axioms turned_both
#print axioms push_cont
#print axioms classical
#print axioms light_time
#print axioms light_shows
#print axioms force
end Lighttime
