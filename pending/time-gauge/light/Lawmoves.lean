import Reallight
import Onedipole

/- **If the states that are found change, then Schrödinger's equation changes them.** `Lighttime.light_time` says that the states of the matter along the course of the light follow the laws `M z` of the matter in the classical light, up to a small error. Suppose the states that are found change on the average by more than `y` at some time up to `T`, and the error in this time is small against `y`. Then the laws `M z` themselves change the states by more than `y / 2` on the average (`law_changes`). The laws keep the length of a state, so this is a change of the state and not of its weight. -/
namespace Lawmoves
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
open OneTime (turn turn_norm)
open Courses Meanbound Bodycourse Drifting Litbody

variable {Ω : Type*} [MeasurableSpace Ω] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {μ : Measure Ω}

/-- **On the average the state has changed by more than `y`.** `own v` is the operator that stands for the state `v` without its phase. For two states of length one, the size of the difference is zero if they agree up to a phase, and one if they exclude each other. -/
def Changed (μ : Measure Ω) (a b : Ω → W) (y : ℝ) : Prop := ENNReal.ofReal y < ∫⁻ z, ENNReal.ofReal ‖own (a z) - own (b z)‖ ∂μ

/-- Two states that are near each other have operators that are near each other. -/
theorem own_near (a b : W) : ‖own a - own b‖ ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
  have e : own a - own b = Friedmann.step a (a - b) + Friedmann.step (a - b) b := by
    have h1 := step_add_right a (a - b) b
    have h2 := step_add_left (a - b) b b
    rw [sub_add_cancel] at h1 h2
    rw [own, own, h1, h2]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have k1 := step_small a (a - b)
  have k2 := step_small (a - b) b
  linarith

/-- **The laws change the states.** -/
theorem law_changes {τ : ℝ → Ω → Ω} {x : Ω → W} (keeps : ∀ t, MeasurePreserving (τ t) μ μ) (mx : StronglyMeasurable x) (whole : ∫ z, ‖x z‖ ^ 2 ∂μ = 1) {M : Ω → ℝ → W ≃ₗᵢ[ℂ] W} {E g T y : ℝ} (g0 : 0 ≤ g) (y0 : 0 < y)
    (near : ∀ t, 0 ≤ t → ∃ b : Ω → ℝ, Integrable b μ ∧ (∀ᵐ z ∂μ, ‖turn (-E * t) • x (τ t z) - M z t (x z)‖ ^ 2 ≤ b z) ∧ ∫ z, b z ∂μ ≤ (g * t) ^ 2)
    (moves : ¬ Hardly μ τ x T y) (small : 4 * (g * T) ≤ y) : ∃ u, 0 ≤ u ∧ u ≤ T ∧ Changed μ (fun z => M z u (x z)) x (y / 2) := by
  unfold Hardly at moves
  push_neg at moves
  obtain ⟨u, u0, uT, big⟩ := moves
  refine ⟨u, u0, uT, ?_⟩
  obtain ⟨b, ib, ae, le⟩ := near u u0
  by_contra no
  refine big ?_
  have no' := not_lt.mp no
  have gu : 0 ≤ g * u := mul_nonneg g0 u0
  have guT : g * u ≤ g * T := mul_le_mul_of_nonneg_left uT g0
  have mb := ib.1.stronglyMeasurable_mk.measurable
  have eb := ib.1.ae_eq_mk
  set b' := ib.1.mk b with hb'
  have hq : Atmost μ (fun z => √|b' z| ^ 2) ((g * u) ^ 2) := by
    refine (lintegral_congr_ae ?_).trans_le (atmost_of_integral (f := fun z => |b z|) ib.abs (fun _ => abs_nonneg _) ?_)
    · filter_upwards [eb] with z hz
      rw [Real.sq_sqrt (abs_nonneg _), ← hz]
    · refine le_trans (le_of_eq (integral_congr_ae ?_)) le
      filter_upwards [ae] with z hz
      exact abs_of_nonneg ((sq_nonneg _).trans hz)
  have int : Integrable (fun z => ‖x z‖ ^ 2) μ := by
    by_contra n
    rw [integral_undef n] at whole
    exact zero_ne_one whole
  have hx : Atmost μ (fun z => ‖x z‖ ^ 2) 1 := atmost_of_integral int (fun _ => sq_nonneg _) whole.le
  have mn := mx.norm.measurable
  have hx' : Atmost μ (fun z => ‖x (τ u z)‖ ^ 2) 1 := (Atmost.comp (keeps u) (mn.pow_const 2)).mpr hx
  have ms : Measurable fun z => √|b' z| := (measurable_norm.comp mb).sqrt
  have c1 := cs (mn.comp (keeps u).measurable) ms (fun _ => norm_nonneg _) (fun _ => Real.sqrt_nonneg _) hx' hq
  have c2 := cs mn ms (fun _ => norm_nonneg _) (fun _ => Real.sqrt_nonneg _) hx hq
  have two := c1.add c2 ((mn.comp (keeps u).measurable).mul ms) (by positivity) (by positivity)
  rw [Real.sqrt_one, one_mul, Real.sqrt_sq gu] at two
  have point : ∀ᵐ z ∂μ, ENNReal.ofReal (gone τ x u z) ≤ ENNReal.ofReal ‖own (M z u (x z)) - own (x z)‖ + ENNReal.ofReal (‖x (τ u z)‖ * √|b' z| + ‖x z‖ * √|b' z|) := by
    filter_upwards [ae, eb] with z hz ez
    rw [← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have t : own (x (τ u z)) = own (turn (-E * u) • x (τ u z)) := (own_turn (turn_norm _) _).symm
    have k := own_near (turn (-E * u) • x (τ u z)) (M z u (x z))
    rw [LinearIsometryEquiv.norm_map, norm_smul, turn_norm, one_mul, ← t] at k
    have r : ‖turn (-E * u) • x (τ u z) - M z u (x z)‖ ≤ √|b' z| := by
      refine Real.le_sqrt_of_sq_le (hz.trans ?_)
      rw [ez]
      exact le_abs_self _
    have k' := k.trans (mul_le_mul_of_nonneg_left r (by positivity))
    have s := norm_add_le (own (x (τ u z)) - own (M z u (x z))) (own (M z u (x z)) - own (x z))
    rw [sub_add_sub_cancel] at s
    unfold gone
    linarith
  unfold Atmost
  refine (lintegral_mono_ae point).trans ?_
  have m2 : Measurable fun z => ENNReal.ofReal (‖x (τ u z)‖ * √|b' z| + ‖x z‖ * √|b' z|) := (((mn.comp (keeps u).measurable).mul ms).add (mn.mul ms)).ennreal_ofReal
  rw [lintegral_add_right _ m2]
  refine (add_le_add no' two).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

omit [InnerProductSpace ℂ W] in
/-- **A field that is not weak.** If the mean square of the field `ε` is at least `m` and the mean of its fourth power is at most `N`, then the field, capped at the size one, has a mean of at least a number that depends only on `m` and `N`. -/
theorem not_weak {ε : Ω → ℝ} {x : Ω → W} {m N : ℝ} (m0 : 0 < m) (N0 : 0 < N) (meas : AEStronglyMeasurable (fun z => min 1 |ε z| * ‖x z‖ ^ 2) μ) (sq : m ≤ ∫ z, ε z ^ 2 * ‖x z‖ ^ 2 ∂μ) (i4 : Integrable (fun z => ε z ^ 4 * ‖x z‖ ^ 2) μ) (four : ∫ z, ε z ^ 4 * ‖x z‖ ^ 2 ∂μ ≤ N) :
    ¬ Atmost μ (fun z => min 1 |ε z| * ‖x z‖ ^ 2) (min 1 (2 * m / N) * m / 4) := fun small => by
  have a0 : 0 < min 1 (2 * m / N) := lt_min one_pos (by positivity)
  have a1 : min 1 (2 * m / N) ≤ 1 := min_le_left _ _
  have a2 : min 1 (2 * m / N) ≤ 2 * m / N := min_le_right _ _
  generalize min 1 (2 * m / N) = a at small a0 a1 a2
  have aN : a * N ≤ 2 * m := by rwa [le_div_iff₀ N0] at a2
  have i2 : Integrable (fun z => ε z ^ 2 * ‖x z‖ ^ 2) μ := by
    by_contra n
    rw [integral_undef n] at sq
    linarith
  obtain ⟨i1, s1⟩ := small.integral_le meas (fun z => by positivity) (by positivity)
  have point : ∀ z, a * (ε z ^ 2 * ‖x z‖ ^ 2) - a ^ 2 / 4 * (ε z ^ 4 * ‖x z‖ ^ 2) ≤ min 1 |ε z| * ‖x z‖ ^ 2 := fun z => by
    have p : a * ε z ^ 2 - a ^ 2 / 4 * ε z ^ 4 ≤ min 1 |ε z| := by
      refine le_min ?_ ?_
      · nlinarith [sq_nonneg (a * ε z ^ 2 / 2 - 1)]
      · rcases le_total |ε z| 1 with l | l
        · have k : ε z ^ 2 ≤ |ε z| := by rw [← sq_abs]; nlinarith [abs_nonneg (ε z)]
          have : 0 ≤ a ^ 2 / 4 * ε z ^ 4 := by positivity
          nlinarith [sq_nonneg (ε z)]
        · nlinarith [sq_nonneg (a * ε z ^ 2 / 2 - 1)]
    have := mul_le_mul_of_nonneg_right p (sq_nonneg ‖x z‖)
    linarith
  have k := integral_mono ((i2.const_mul a).sub (i4.const_mul (a ^ 2 / 4))) i1 point
  have e : ∫ z, (a * (ε z ^ 2 * ‖x z‖ ^ 2) - a ^ 2 / 4 * (ε z ^ 4 * ‖x z‖ ^ 2)) ∂μ = a * ∫ z, ε z ^ 2 * ‖x z‖ ^ 2 ∂μ - a ^ 2 / 4 * ∫ z, ε z ^ 4 * ‖x z‖ ^ 2 ∂μ := by
    rw [integral_sub (i2.const_mul a) (i4.const_mul _), integral_const_mul, integral_const_mul]
  have k' := e.symm.le.trans (k.trans s1)
  have k1 := mul_le_mul_of_nonneg_left sq a0.le
  have k2 := mul_le_mul_of_nonneg_left four (by positivity : 0 ≤ a ^ 2 / 4)
  have k3 := mul_le_mul_of_nonneg_left aN (by positivity : 0 ≤ a / 4)
  have am : 0 < a * m := mul_pos a0 m0
  nlinarith

#print axioms own_near
#print axioms law_changes
#print axioms not_weak
end Lawmoves
