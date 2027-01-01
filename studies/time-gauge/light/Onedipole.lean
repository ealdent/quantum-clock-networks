import Mustchange

/- **A body that feels the light by one quantity `d` must change.** The body has finitely many levels, the energy `h` and the quantity `d`, for example the dipole of an atom. The light acts by a number `ε z` times `d`. The only condition on the body is that no state is left alone both by `h` and by `d`, up to a factor. Then `h` and `d` together do at least a fixed amount to every state (`both_move`). So the strength of the light, capped at the size one, is bounded by the change of the body along the course of the light (`dipole_small`). For light of a given strength this gives a fixed change in a fixed time (`must_dipole`). -/
namespace Onedipole
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open Standstill (acts)
open Pushed Stirring
open Courses Meanbound Bodycourse Drifting Answered Litbody Mustchange

universe u

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **No state is left alone by both operators.** At most one of the two gives back a multiple of the state. -/
def Apart (h d : W →L[ℂ] W) : Prop := ∀ q : W, ‖q‖ = 1 → (∃ c : ℂ, h q = c • q) → (∃ c : ℂ, d q = c • q) → False

/-- **The two operators together do at least a fixed amount to every state.** -/
theorem both_move [FiniteDimensional ℂ W] {h d : W →L[ℂ] W} (apart : Apart h d) : ∃ c : ℝ, 0 < c ∧ ∀ q : W, ‖q‖ = 1 → c ≤ ‖pushed h q‖ + ‖pushed d q‖ := by
  haveI : ProperSpace W := FiniteDimensional.proper ℂ W
  rcases (Metric.sphere (0 : W) 1).eq_empty_or_nonempty with none | some
  · exact ⟨1, one_pos, fun q one => absurd (mem_sphere_zero_iff_norm.mpr one) (by rw [none]; exact Set.notMem_empty q)⟩
  have cont : Continuous fun q : W => ‖pushed h q‖ + ‖pushed d q‖ := by
    unfold pushed
    fun_prop
  obtain ⟨q, hq, least⟩ := (isCompact_sphere (0 : W) 1).exists_isMinOn some cont.continuousOn
  have one := mem_sphere_zero_iff_norm.mp hq
  refine ⟨_, ?_, fun p hp => least (mem_sphere_zero_iff_norm.mpr hp)⟩
  refine lt_of_le_of_ne (by positivity) fun e => ?_
  have a := norm_nonneg (pushed h q)
  have b := norm_nonneg (pushed d q)
  exact apart q one ((pushed_zero one).mp (norm_le_zero_iff.mp (by linarith))) ((pushed_zero one).mp (norm_le_zero_iff.mp (by linarith)))

/-- **One state of the body and one field.** -/
theorem dipole_point {h d : W →L[ℂ] W} {c : ℝ} (low : ∀ q : W, ‖q‖ = 1 → c ≤ ‖pushed h q‖ + ‖pushed d q‖) (ε : ℝ) (v : W) : c * (min 1 |ε| * ‖v‖ ^ 2) ≤ 2 * ‖acts h (own v)‖ + ‖acts (h + ε • d) (own v)‖ := by
  have g : ‖acts (ε • d) (own v)‖ ≤ ‖acts (h + ε • d) (own v)‖ + ‖acts h (own v)‖ := by
    have e : acts (ε • d) (own v) = acts (h + ε • d) (own v) - acts h (own v) := by rw [acts_plus]; abel
    rw [e]
    exact norm_sub_le _ _
  by_cases v0 : v = 0
  · rw [v0, norm_zero]
    have a1 := norm_nonneg (acts h (own (0 : W)))
    have a2 := norm_nonneg (acts (h + ε • d) (own (0 : W)))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    linarith
  have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr v0
  have one : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  have k := low _ one
  have b1 := pushed_le_acts h v0
  have b2 := pushed_le_acts (ε • d) v0
  rw [pushed_real] at b2
  have m0 : 0 ≤ min 1 |ε| := le_min zero_le_one (abs_nonneg _)
  have h1 := mul_le_mul_of_nonneg_right (min_le_left 1 |ε|) (norm_nonneg (pushed h (‖v‖⁻¹ • v)))
  have h2 := mul_le_mul_of_nonneg_right (min_le_right 1 |ε|) (norm_nonneg (pushed d (‖v‖⁻¹ • v)))
  have k2 := mul_le_mul_of_nonneg_left k (mul_nonneg m0 (sq_nonneg ‖v‖))
  have k3 : min 1 |ε| * ‖v‖ ^ 2 * (‖pushed h (‖v‖⁻¹ • v)‖ + ‖pushed d (‖v‖⁻¹ • v)‖) ≤ ‖v‖ ^ 2 * (‖pushed h (‖v‖⁻¹ • v)‖ + |ε| * ‖pushed d (‖v‖⁻¹ • v)‖) := by
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg ‖v‖)
    linarith
  linarith

variable [CompleteSpace W] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {τ : ℝ → Ω → Ω} {R : ℝ → W ≃ₗᵢ[ℂ] W} {F : Ω → W →L[ℂ] W} {x r : Ω → W} {E g : ℝ} {h d : W →L[ℂ] W} {D : Submodule ℝ (W →L[ℂ] W)} {n : Ω → ℝ} {a K A L T s y c : ℝ}

/-- **If the body hardly changes, the light that acts on it is weak.** -/
theorem dipole_small [SFinite μ] (lit : Lit μ τ R F x r E g h D n a K A L T s) (c0 : 0 < c) (low : ∀ q : W, ‖q‖ = 1 → c ≤ ‖pushed h q‖ + ‖pushed d q‖) {ε : Ω → ℝ} (hF : ∀ z, F z = ε z • d) (y0 : 0 ≤ y) (still : Hardly μ τ x T y) :
    Atmost μ (fun z => min 1 |ε z| * ‖x z‖ ^ 2) (c⁻¹ * (2 * byenergy ‖h‖ a K A T y g + byforce ‖h‖ a K L s y g)) := by
  have hn0 := norm_nonneg h
  have b0 := byforce_pos hn0 lit.seen.d0 lit.seen.K0 lit.L0 lit.s0 y0 lit.g0
  have a0 := byenergy_pos hn0 lit.seen.d0 lit.seen.K0 lit.A0 (lit.s0.trans_le lit.sT) y0 lit.g0
  have mα := energy_meas h lit.seen.state
  have tot := (((lit.energy y0 still).const_mul zero_le_two).add (lit.force y0 still) (mα.const_mul 2) (by positivity) b0).const_mul (inv_pos.mpr c0).le
  refine tot.mono fun z => ?_
  have k := dipole_point low (ε z) (x z)
  rw [← hF z] at k
  rw [← div_eq_inv_mul, le_div_iff₀ c0, mul_comm]
  exact k

/-- **For all light with the given bounds.** If the strength of the light on the body, capped at the size one, is more than `σ` on the average, then the state of the body changes at some time up to `T` by more than `y` on the average. -/
def Moves (h d : W →L[ℂ] W) (a K A L s σ y g₀ T₀ : ℝ) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] (τ : ℝ → Ω → Ω) (R : ℝ → W ≃ₗᵢ[ℂ] W) (F : Ω → W →L[ℂ] W) (x r : Ω → W) (E g : ℝ) (D : Submodule ℝ (W →L[ℂ] W)) (n ε : Ω → ℝ) (T : ℝ),
    Lit μ τ R F x r E g h D n a K A L T s → (∀ z, F z = ε z • d) → g ≤ g₀ → T₀ ≤ T → ¬ Atmost μ (fun z => min 1 |ε z| * ‖x z‖ ^ 2) σ → ¬ Hardly μ τ x T y

/-- **The body must change.** The numbers `y`, `g₀` and `T₀` depend only on the body and on the bounds for the light. -/
theorem must_dipole [FiniteDimensional ℂ W] (apart : Apart h d) {σ : ℝ} (a0 : 0 ≤ a) (K0 : 0 ≤ K) (A0 : 0 ≤ A) (L0 : 0 ≤ L) (s0 : 0 < s) (σ0 : 0 < σ) :
    ∃ y g₀ T₀ : ℝ, 0 < y ∧ 0 < g₀ ∧ 0 < T₀ ∧ Moves.{u} h d a K A L s σ y g₀ T₀ := by
  obtain ⟨c, c0, low⟩ := both_move apart
  obtain ⟨t, g₀, T₀, t0, ts, g₀0, T₀0, ht⟩ := times (η := c * σ / 3) (norm_nonneg h) a0 K0 L0 A0 (by positivity) s0
  refine ⟨t ^ 2, g₀, T₀, by positivity, g₀0, T₀0, fun μ _ τ R F x r E g D n ε T lit hF gle Tle strong still => strong ?_⟩
  obtain ⟨ha, hb⟩ := ht g T lit.g0 gle Tle
  refine (dipole_small (lit.shorter t0 ts) c0 low hF (sq_nonneg t) still).weaken ?_
  rw [← div_eq_inv_mul, div_le_iff₀ c0]
  linarith

#print axioms both_move
#print axioms dipole_point
#print axioms dipole_small
#print axioms must_dipole
end Onedipole
