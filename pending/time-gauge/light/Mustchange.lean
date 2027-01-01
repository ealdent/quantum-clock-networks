import Litbody

/- **A body with finitely many levels on which light acts must change, however many waves the light has.** The body has the property `Stirring.Stirs`: no force of the light is hidden by a state of one energy. Fix the bounds `K`, `A`, `L` for the light and a strength `σ > 0`. Then there are numbers `y > 0`, `g₀ > 0` and `T₀` that depend only on the body, on these bounds and on `σ`. For all light with these bounds, if the light acts on the body more strongly than `σ`, the rest is at most `g₀` and the time is at least `T₀`, then at some time the state of the body has changed on the average by more than `y` (`must_capped`, `must_change`, `must_force`, for three ways to count the strength). No number of waves and no frequency is in the statement. -/
namespace Mustchange
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open Stirring
open Courses Meanbound Bodycourse Drifting Litbody

universe u

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Two means that are small enough. -/
theorem small_sum {q σ : ℝ} (q0 : 0 ≤ q) (σ0 : 0 < σ) : ∃ η, 0 < η ∧ ∀ a b, a ≤ η → b ≤ η → q * √a + a + b ≤ σ := by
  have Q : 0 < q + 2 := by linarith
  have w0 : 0 < min 1 (σ / (q + 2)) := lt_min one_pos (div_pos σ0 Q)
  have w1 : min 1 (σ / (q + 2)) ≤ 1 := min_le_left _ _
  have w2 : min 1 (σ / (q + 2)) ≤ σ / (q + 2) := min_le_right _ _
  generalize min 1 (σ / (q + 2)) = w at w0 w1 w2
  refine ⟨w ^ 2, by positivity, fun a b ha hb => ?_⟩
  have sa : √a ≤ w := (Real.sqrt_le_sqrt ha).trans_eq (Real.sqrt_sq w0.le)
  have ww : w ^ 2 ≤ w := by nlinarith
  have k : (q + 2) * w ≤ σ := by rw [le_div_iff₀ Q] at w2; linarith
  have qa := mul_le_mul_of_nonneg_left sa q0
  linarith

/-- The same for the bound with roots only. -/
theorem small_roots {p q σ : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q) (σ0 : 0 < σ) : ∃ η, 0 < η ∧ ∀ a b, a ≤ η → b ≤ η → p * √a + q * √b ≤ σ := by
  have Q : 0 < p + q + 1 := by linarith
  have w0 : 0 < σ / (p + q + 1) := div_pos σ0 Q
  refine ⟨(σ / (p + q + 1)) ^ 2, by positivity, fun a b ha hb => ?_⟩
  have sa : √a ≤ σ / (p + q + 1) := (Real.sqrt_le_sqrt ha).trans_eq (Real.sqrt_sq w0.le)
  have sb : √b ≤ σ / (p + q + 1) := (Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_sq w0.le)
  have k : (p + q + 1) * (σ / (p + q + 1)) = σ := by field_simp
  have pa := mul_le_mul_of_nonneg_left sa p0
  have qb := mul_le_mul_of_nonneg_left sb q0
  linarith

/-- A change, a rest and a time that make both means small. -/
theorem times {hn d K L A η s₁ : ℝ} (hn0 : 0 ≤ hn) (d0 : 0 ≤ d) (K0 : 0 ≤ K) (L0 : 0 ≤ L) (A0 : 0 ≤ A) (η0 : 0 < η) (s0 : 0 < s₁) :
    ∃ t g₀ T₀ : ℝ, 0 < t ∧ t ≤ s₁ ∧ 0 < g₀ ∧ 0 < T₀ ∧ ∀ g T, 0 ≤ g → g ≤ g₀ → T₀ ≤ T → byenergy hn d K A T (t ^ 2) g ≤ η ∧ byforce hn d K L t (t ^ 2) g ≤ η := by
  have dK : 0 ≤ 2 * d * (√2 * K) := by positivity
  have P0 : 0 < 2 * hn + 2 * d * (√2 * K) + 2 * L + 1 := by linarith
  generalize hP : 2 * hn + 2 * d * (√2 * K) + 2 * L + 1 = P at P0
  have t0 : 0 < min s₁ (min 1 (η / (3 * P))) := lt_min s0 (lt_min one_pos (by positivity))
  have t1 : min s₁ (min 1 (η / (3 * P))) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have t2 : min s₁ (min 1 (η / (3 * P))) ≤ η / (3 * P) := (min_le_right _ _).trans (min_le_right _ _)
  have t3 : min s₁ (min 1 (η / (3 * P))) ≤ s₁ := min_le_left _ _
  generalize min s₁ (min 1 (η / (3 * P))) = t at t0 t1 t2 t3
  have Pt : P * t ≤ η / 3 := by rw [le_div_iff₀ (by positivity)] at t2; linarith
  have Pe : P * t = 2 * hn * t + 2 * d * (√2 * K * t) + 2 * (L * t) + t := by rw [← hP]; ring
  refine ⟨t, η / 6, 3 * (1 + 2 * A) / η, t0, t3, by positivity, by positivity, fun g T g0 gle Tle => ?_⟩
  have T0 : 0 < T := lt_of_lt_of_le (by positivity) Tle
  have tt : t ^ 2 ≤ t := by nlinarith
  have rt : √(t ^ 2) = t := Real.sqrt_sq t0.le
  have e1 : (t ^ 2 + 2 * A) / T ≤ η / 3 := by
    rw [div_le_iff₀ T0]
    have k : 3 * (1 + 2 * A) ≤ T * η := by rw [div_le_iff₀ η0] at Tle; exact Tle
    nlinarith
  have e2 : t ^ 2 / t = t := by field_simp
  have ht : 2 * hn * t ^ 2 ≤ 2 * hn * t := mul_le_mul_of_nonneg_left tt (by positivity)
  have Lt : 0 ≤ L * t := by positivity
  unfold byenergy byforce rate
  rw [rt, e2]
  constructor <;> linarith

/-- **The statement for all light with the given bounds.** The strength of the light on the body is counted once in the field, as in `Litbody.light_small`. -/
def Changes (h : W →L[ℂ] W) (D : Submodule ℝ (W →L[ℂ] W)) (d K A L s σ y g₀ T₀ : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] (τ : ℝ → Ω → Ω) (R : ℝ → W ≃ₗᵢ[ℂ] W) (F : Ω → W →L[ℂ] W) (x r : Ω → W) (E g : ℝ) (n : Ω → ℝ) (T : ℝ),
    Lit μ τ R F x r E g h D n d K A L T s → g ≤ g₀ → T₀ ≤ T → ¬ Atmost μ (fun z => (n z)⁻¹ * ‖F z (x z)‖ ^ 2) σ → ¬ Hardly μ τ x T y

/-- **The same with the mean square of the force as the strength.** `M` bounds the mean of the fourth power of the field. -/
def Forced (h : W →L[ℂ] W) (D : Submodule ℝ (W →L[ℂ] W)) (d K M A L s σ y g₀ T₀ : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] (τ : ℝ → Ω → Ω) (R : ℝ → W ≃ₗᵢ[ℂ] W) (F : Ω → W →L[ℂ] W) (x r : Ω → W) (E g : ℝ) (n : Ω → ℝ) (T : ℝ),
    Lit μ τ R F x r E g h D n d K A L T s → Atmost μ (fun z => n z ^ 4 * ‖x z‖ ^ 2) M → g ≤ g₀ → T₀ ≤ T → ¬ Atmost μ (fun z => ‖F z (x z)‖ ^ 2) σ → ¬ Hardly μ τ x T y

/-- **The statement with the field capped at the size one**, as in `Litbody.capped_small`. -/
def Capped (h : W →L[ℂ] W) (D : Submodule ℝ (W →L[ℂ] W)) (d K A L s σ y g₀ T₀ : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] (τ : ℝ → Ω → Ω) (R : ℝ → W ≃ₗᵢ[ℂ] W) (F : Ω → W →L[ℂ] W) (x r : Ω → W) (E g : ℝ) (n : Ω → ℝ) (T : ℝ),
    Lit μ τ R F x r E g h D n d K A L T s → g ≤ g₀ → T₀ ≤ T → ¬ Atmost μ (fun z => min 1 (n z) * ((n z)⁻¹ ^ 2 * ‖F z (x z)‖ ^ 2)) σ → ¬ Hardly μ τ x T y

/-- **A body on which light acts must change, however many waves the light has.** The strength of the light is counted with the field capped at the size one. -/
theorem must_capped [FiniteDimensional ℂ W] {h : W →L[ℂ] W} {D : Submodule ℝ (W →L[ℂ] W)} (stirs : Stirs h D) {d K A L s σ : ℝ} (d0 : 0 ≤ d) (K0 : 0 ≤ K) (A0 : 0 ≤ A) (L0 : 0 ≤ L) (s0 : 0 < s) (σ0 : 0 < σ) :
    ∃ y g₀ T₀ : ℝ, 0 < y ∧ 0 < g₀ ∧ 0 < T₀ ∧ Capped.{u} h D d K A L s σ y g₀ T₀ := by
  obtain ⟨c, c0, ans⟩ := answers stirs d (half_pos σ0)
  obtain ⟨t, g₀, T₀, t0, ts, g₀0, T₀0, ht⟩ := times (η := c * σ / 6) (norm_nonneg h) d0 K0 L0 A0 (by positivity) s0
  refine ⟨t ^ 2, g₀, T₀, by positivity, g₀0, T₀0, fun μ _ τ R F x r E g n T lit gle Tle strong still => strong ?_⟩
  obtain ⟨ha, hb⟩ := ht g T lit.g0 gle Tle
  refine (capped_small (lit.shorter t0 ts) ans c0 (half_pos σ0).le (sq_nonneg t) still).weaken ?_
  have k2 : (2 * byenergy ‖h‖ d K A T (t ^ 2) g + byforce ‖h‖ d K L t (t ^ 2) g) / c ≤ σ / 2 := by
    rw [div_le_iff₀ c0]; linarith
  unfold capped
  linarith

/-- **The same with the whole field counted once.** -/
theorem must_change [FiniteDimensional ℂ W] {h : W →L[ℂ] W} {D : Submodule ℝ (W →L[ℂ] W)} (stirs : Stirs h D) {d K A L s σ : ℝ} (d0 : 0 ≤ d) (K0 : 0 ≤ K) (A0 : 0 ≤ A) (L0 : 0 ≤ L) (s0 : 0 < s) (σ0 : 0 < σ) :
    ∃ y g₀ T₀ : ℝ, 0 < y ∧ 0 < g₀ ∧ 0 < T₀ ∧ Changes.{u} h D d K A L s σ y g₀ T₀ := by
  have e0 : 0 < σ / (2 * (K + 1)) := by positivity
  have eK : σ / (2 * (K + 1)) * K ≤ σ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  generalize σ / (2 * (K + 1)) = e at e0 eK
  obtain ⟨c, c0, ans⟩ := answers stirs d e0
  obtain ⟨η, η0, hη⟩ := small_sum (Real.sqrt_nonneg (2 * ‖h‖ * K ^ 2)) (σ := c * σ / 2) (by positivity)
  obtain ⟨t, g₀, T₀, t0, ts, g₀0, T₀0, ht⟩ := times (norm_nonneg h) d0 K0 L0 A0 η0 s0
  refine ⟨t ^ 2, g₀, T₀, by positivity, g₀0, T₀0, fun μ _ τ R F x r E g n T lit gle Tle strong still => strong ?_⟩
  obtain ⟨ha, hb⟩ := ht g T lit.g0 gle Tle
  refine (light_small (lit.shorter t0 ts) ans c0 e0.le (sq_nonneg t) still).weaken ?_
  have k := hη _ _ ha hb
  have k2 : (√(2 * ‖h‖ * K ^ 2) * √(byenergy ‖h‖ d K A T (t ^ 2) g) + byenergy ‖h‖ d K A T (t ^ 2) g + byforce ‖h‖ d K L t (t ^ 2) g) / c ≤ σ / 2 := by
    rw [div_le_iff₀ c0]; linarith
  unfold first
  linarith

/-- **The same with the mean square of the force as the strength.** -/
theorem must_force [FiniteDimensional ℂ W] {h : W →L[ℂ] W} {D : Submodule ℝ (W →L[ℂ] W)} (stirs : Stirs h D) {d K M A L s σ : ℝ} (d0 : 0 ≤ d) (K0 : 0 ≤ K) (A0 : 0 ≤ A) (L0 : 0 ≤ L) (s0 : 0 < s) (σ0 : 0 < σ) :
    ∃ y g₀ T₀ : ℝ, 0 < y ∧ 0 < g₀ ∧ 0 < T₀ ∧ Forced.{u} h D d K M A L s σ y g₀ T₀ := by
  have e0 : 0 < σ / (2 * (K ^ 2 + 1)) := by positivity
  have eK : σ / (2 * (K ^ 2 + 1)) * K ^ 2 ≤ σ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [sq_nonneg K]
  generalize σ / (2 * (K ^ 2 + 1)) = e at e0 eK
  obtain ⟨c, c0, ans⟩ := answers stirs d e0
  obtain ⟨η, η0, hη⟩ := small_roots (p := √(2 * ‖h‖ * M) + √(2 * ‖h‖ * K ^ 2)) (q := √(2 * ‖h‖ * K ^ 2 + 2 * d * (K * √M))) (σ := c * σ / 2) (by positivity) (Real.sqrt_nonneg _) (by positivity)
  obtain ⟨t, g₀, T₀, t0, ts, g₀0, T₀0, ht⟩ := times (norm_nonneg h) d0 K0 L0 A0 η0 s0
  refine ⟨t ^ 2, g₀, T₀, by positivity, g₀0, T₀0, fun μ _ τ R F x r E g n T lit quart gle Tle strong still => strong ?_⟩
  obtain ⟨ha, hb⟩ := ht g T lit.g0 gle Tle
  refine (force_small (lit.shorter t0 ts) ans c0 e0.le quart (sq_nonneg t) still).weaken ?_
  have k := hη _ _ ha hb
  have k2 : (√(2 * ‖h‖ * M) * √(byenergy ‖h‖ d K A T (t ^ 2) g) + √(2 * ‖h‖ * K ^ 2) * √(byenergy ‖h‖ d K A T (t ^ 2) g) + √(2 * ‖h‖ * K ^ 2 + 2 * d * (K * √M)) * √(byforce ‖h‖ d K L t (t ^ 2) g)) / c ≤ σ / 2 := by
    rw [div_le_iff₀ c0]; linarith
  unfold second
  linarith

#print axioms small_sum
#print axioms small_roots
#print axioms times
#print axioms must_capped
#print axioms must_change
#print axioms must_force
end Mustchange
