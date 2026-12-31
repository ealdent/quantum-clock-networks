import Strength
import Atomlight
import Truecounts

/- **Matter in true light.** This is `Strength` for the waves of a field. The matter exchanges quanta with finitely many waves through the lowering operators of the field: the hand of a wave times the root of its number of quanta. The root is counted in units of `√(N k)`, and numbers above `N k` count as `N k`. In a state of light and matter that never changes, the matter obeys Schrödinger's equation with a classical wave. The wave has an amplitude and a phase, and it goes on in time. -/
namespace Truelight
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight ContinuousLinearMap
open Histories hiding push
open Accord hiding only
open Stored Waveclocks Overtones Travels Anyroom MeasureTheory
open Atomlight Truecounts Strength

section weights
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {g g' : (κ →₀ ℕ) → ℂ} {hg : ∀ n, ‖g n‖ ≤ 1} {hg' : ∀ n, ‖g' n‖ ≤ 1}

omit [CompleteSpace W] in
theorem weigh_only (n : κ →₀ ℕ) (w : W) : weigh g hg (only n w) = only n (g n • w) := by
  classical
  refine same fun m => ?_
  rw [weigh_at, only_at, only_at]
  split_ifs with e
  · rw [e]
  · rw [smul_zero]

/-- The reverse of a weight is the weight with the mirrored numbers. -/
theorem weigh_star : adjoint (weigh (W := W) g hg) = weigh (fun n => conj (g n)) fun n => by rw [RCLike.norm_conj]; exact hg n := by
  refine ContinuousLinearMap.ext fun x => same fun n => ext_inner_left ℂ fun w => ?_
  rw [weigh_at, ← only_inner, adjoint_inner_right, weigh_only, only_inner, inner_smul_left, inner_smul_right]

omit [CompleteSpace W] in
/-- The law without the interaction leaves a weight alone. -/
theorem weigh_law (t : ℝ) (v : Field κ W) : weigh g hg (law f R t v) = law f R t (weigh g hg v) := by
  refine same fun n => ?_
  rw [weigh_at, law, swing_at, swing_at, weigh_at, map_smul, smul_comm]

omit [CompleteSpace W] in
/-- A weight leaves the matter alone. -/
theorem weigh_beside (B : W →L[ℂ] W) : weigh g hg * beside (κ := κ) B = beside B * weigh g hg := by
  refine ContinuousLinearMap.ext fun x => same fun n => ?_
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, weigh_at, beside_at, beside_at, weigh_at, map_smul]

omit [CompleteSpace W] in
theorem weigh_weigh : weigh (W := W) g hg * weigh g' hg' = weigh g' hg' * weigh g hg := by
  refine ContinuousLinearMap.ext fun x => same fun n => ?_
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, weigh_at, weigh_at, weigh_at, weigh_at, smul_comm]

/-- **A real weight.** The state at each pattern `n` is multiplied by the real number `θ n`. -/
noncomputable def shade (θ : (κ →₀ ℕ) → ℝ) (h : ∀ n, |θ n| ≤ 1) : Field κ W →L[ℂ] Field κ W := weigh (fun n => (θ n : ℂ)) fun n => by rw [Complex.norm_real]; exact h n

omit [CompleteSpace W] in
theorem shade_at (θ : (κ →₀ ℕ) → ℝ) (h : ∀ n, |θ n| ≤ 1) (v : Field κ W) (n : κ →₀ ℕ) : shade θ h v n = (θ n : ℂ) • v n := weigh_at v n

theorem shade_star (θ : (κ →₀ ℕ) → ℝ) (h : ∀ n, |θ n| ≤ 1) : adjoint (shade (W := W) θ h) = shade θ h := by
  rw [shade, weigh_star]
  simp only [Complex.conj_ofReal]

/-- The strength of a wave can be measured. -/
theorem dim_star (k : κ) (M : ℕ) : adjoint (dim (W := W) k M) = dim k M := by
  rw [dim, weigh_star]
  simp only [Complex.conj_ofReal]

omit [Countable κ] [CompleteSpace W] in
/-- Squared lengths of finitely many states of a field can be compared pattern by pattern. -/
theorem sum_at_le {A : Type*} [Fintype A] {u : A → Field κ W} {v : Field κ W} {C : ℝ} (h : ∀ n, ∑ a, ‖u a n‖ ^ 2 ≤ C ^ 2 * ‖v n‖ ^ 2) : ∑ a, ‖u a‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by
  have i : ∀ a, Integrable (fun n => ‖u a n‖ ^ 2) (Measure.count : Measure (κ →₀ ℕ)) := fun a => (Lp.memLp (u a)).norm.integrable_sq
  have e : ∀ a, ‖u a‖ ^ 2 = ∫ n, ‖u a n‖ ^ 2 ∂Measure.count := fun a => size_at _
  rw [Finset.sum_congr rfl fun a _ => e a, size_at v, ← integral_finset_sum _ fun a _ => i a, ← integral_const_mul]
  exact integral_mono (integrable_finset_sum _ fun a _ => i a) ((Lp.memLp v).norm.integrable_sq.const_mul _) h

variable {A : Type*} [Fintype A]

/-- **A soft question changes little when a quantum is taken out.** -/
theorem shade_slow (θ : A → (κ →₀ ℕ) → ℝ) (h1 : ∀ a n, |θ a n| ≤ 1) {γ : ℝ} (k : κ) (step : ∀ n, ∑ a, (θ a (n + Finsupp.single k 1) - θ a n) ^ 2 ≤ γ ^ 2) (x : Field κ W) :
    ∑ a, ‖shade (θ a) (h1 a) (hand k x) - hand k (shade (θ a) (h1 a) x)‖ ^ 2 ≤ (γ * ‖x‖) ^ 2 := by
  refine (sum_at_le (v := hand k x) (C := γ) fun n => ?_).trans ?_
  · have e : ∀ a, (shade (θ a) (h1 a) (hand k x) - hand k (shade (θ a) (h1 a) x)) n = ((θ a n : ℂ) - (θ a (n + Finsupp.single k 1) : ℂ)) • hand k x n := fun a => by
      rw [at_sub, shade_at, hand_at (f := shade (θ a) (h1 a) x), shade_at, hand_at, sub_smul]
    simp only [e, norm_smul, mul_pow]
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ((le_of_eq (Finset.sum_congr rfl fun a _ => ?_)).trans (step n)) (sq_nonneg _)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hand_small k x) 2) (sq_nonneg _)

/-- **A soft question changes little when a quantum is put in.** -/
theorem shade_back (θ : A → (κ →₀ ℕ) → ℝ) (h1 : ∀ a n, |θ a n| ≤ 1) {γ : ℝ} (k : κ) (step : ∀ n, ∑ a, (θ a (n + Finsupp.single k 1) - θ a n) ^ 2 ≤ γ ^ 2) (x : Field κ W) :
    ∑ a, ‖shade (θ a) (h1 a) (adjoint (take (W := W) (Finsupp.single k 1)) x) - adjoint (take (W := W) (Finsupp.single k 1)) (shade (θ a) (h1 a) x)‖ ^ 2 ≤ (γ * ‖x‖) ^ 2 := by
  classical
  refine (sum_at_le (v := adjoint (take (W := W) (Finsupp.single k 1)) x) (C := γ) fun n => ?_).trans ?_
  · by_cases hn : Finsupp.single k 1 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + Finsupp.single k 1 := ⟨n - Finsupp.single k 1, (tsub_add_cancel_of_le hn).symm⟩
      have e : ∀ a, (shade (θ a) (h1 a) (adjoint (take (W := W) (Finsupp.single k 1)) x) - adjoint (take (W := W) (Finsupp.single k 1)) (shade (θ a) (h1 a) x)) (m + Finsupp.single k 1) = ((θ a (m + Finsupp.single k 1) : ℂ) - (θ a m : ℂ)) • x m := fun a => by
        rw [at_sub, shade_at, put_at, put_at, shade_at, sub_smul]
      simp only [e, norm_smul, mul_pow]
      rw [← Finset.sum_mul, put_at]
      refine mul_le_mul_of_nonneg_right ((le_of_eq (Finset.sum_congr rfl fun a _ => ?_)).trans (step m)) (sq_nonneg _)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · have e : ∀ a, (shade (θ a) (h1 a) (adjoint (take (W := W) (Finsupp.single k 1)) x) - adjoint (take (W := W) (Finsupp.single k 1)) (shade (θ a) (h1 a) x)) n = 0 := fun a => by
        rw [at_sub, shade_at, put_none _ _ hn, put_none _ _ hn, smul_zero, sub_zero]
      exact (Finset.sum_nonpos fun a _ => by rw [e a, norm_zero, zero_pow two_ne_zero]).trans (by positivity)
  · rw [mul_pow]
    have small : ‖adjoint (take (W := W) (Finsupp.single k 1))‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map, ← hand_take]; exact swap_small _ _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (Anyclocks.below small x) 2) (sq_nonneg _)

omit [CompleteSpace W] in
/-- Where the weight is not zero, the strength of the wave `k` is `ρ` up to `σ`. Then this holds for every state after the weight. -/
theorem shade_window (θ : (κ →₀ ℕ) → ℝ) (h : ∀ n, |θ n| ≤ 1) (k : κ) (M : ℕ) {ρ σ : ℝ} (win : ∀ n, θ n ≠ 0 → |root M (n k) - ρ| ≤ σ) (x : Field κ W) : ‖dim k M (shade θ h x) - (ρ : ℂ) • shade θ h x‖ ≤ σ * ‖shade θ h x‖ := by
  refine norm_le_at fun n => ?_
  rw [at_sub, dim_at, at_smul, ← sub_smul, norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  by_cases z : θ n = 0
  · rw [shade_at, z, Complex.ofReal_zero, zero_smul, norm_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (win n z) (norm_nonneg _)

omit [Countable κ] in
theorem abs_le_of_unity {θ : A → ℝ} (h : ∑ a, θ a ^ 2 = 1) (a : A) : |θ a| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, ← h]
  exact Finset.single_le_sum (fun b _ => sq_nonneg (θ b)) (Finset.mem_univ a)

end weights

section light
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- **The energy with which matter and true light act on each other.** With the wave `k`, the matter does `g k` and the lowering operator takes a quantum out of the wave, or the reverse. `strong k (N k)` is the lowering operator of the wave `k` in units of `√(N k)`: the hand times the root of the number of quanta, where numbers above `N k` count as `N k`. So `g k` is the action of the matter in a wave with `N k` quanta. -/
noncomputable def glow (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) : Field κ W →L[ℂ] Field κ W := ∑ k ∈ s, (beside (g k) * strong k (N k) + adjoint (beside (g k) * strong k (N k)))

theorem glow_pull (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) : glow g N s = pull hand (fun k => beside (g k)) (fun k => dim k (N k)) s := by
  simp only [glow, pull, strong, mul_assoc]

omit [Countable κ] in
/-- The size of the force of a classical wave with amplitudes of at most one. -/
theorem drive_le (g : κ → W →L[ℂ] W) (ω : κ → ℝ) (s : Finset κ) {a : κ → ℂ} (a1 : ∀ k, ‖a k‖ ≤ 1) (t : ℝ) : ‖drive g ω s a t‖ ≤ ∑ k ∈ s, 2 * ‖g k‖ :=
  norm_sum_le_of_le _ fun k _ => (norm_add_le _ _).trans (by
    rw [LinearIsometryEquiv.norm_map, norm_smul, norm_mul, turn_norm, mul_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr (a1 k)) (norm_nonneg (g k))])

/-- **True light and matter.** The matter is anything, with any law `R` of its own. The strength of the wave `k` is the root of its number of quanta, in units of `√(N k)`. It changes by at most `√(1 / N k)` when a quantum is taken out. -/
theorem true_strong {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) {η : ℝ} (hη : ∀ k ∈ s, √(1 / N k) ≤ η) (hU : Evolves (law f R) U fun _ => glow g N s) :
    Strong (law f R) U hand (fun k => beside (g k)) (fun k => dim k (N k)) (fun k => -f k) η s where
  full k := by rw [hand_take]; exact lower_full _
  small := (waves f R).small
  others := (waves f R).others
  free i j ij := by
    rw [hand_take, hand_take]
    refine (put_take (p := Finsupp.single j 1) (q := Finsupp.single i 1) fun k => ?_).symm.eq
    by_cases e : j = k
    · right; subst e; exact Finsupp.single_eq_of_ne (Ne.symm ij)
    · left; exact Finsupp.single_eq_of_ne (Ne.symm e)
  apart i j := by rw [hand_take]; exact (beside_take _ _).eq
  aside i j := by rw [hand_take]; exact (beside_put _ _).eq
  ticks k t x := by
    have := (waves f R).ticks k t (Set.mem_univ t) x
    rw [zero_mul] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  real k := dim_star k (N k)
  capped k := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact dim_small k (N k) v
  inert i j := weigh_beside (g j)
  alien i j ij := by
    show dim i (N i) * hand j = hand j * dim i (N i)
    have z : (Finsupp.single j 1 : κ →₀ ℕ) i = 0 := by
      classical
      rw [Finsupp.single_apply, if_neg (Ne.symm ij)]
    refine ContinuousLinearMap.ext fun x => same fun n => ?_
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, dim_at, hand_at, hand_at, dim_at, Finsupp.add_apply, z, add_zero]
  slow k hk := (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, norm_sub_rev]
    exact hand_dim k k (N k) v).trans (hη k hk)
  whole := by rw [← glow_pull]; exact hU

variable {A : Type*} [Fintype A]

/-- **A soft question about the numbers of quanta.** The weights `θ a` share out every pattern: their squares add up to one. From one pattern to the next they change by at most `γ` in the mean square. -/
theorem sorts_light (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (θ : A → (κ →₀ ℕ) → ℝ) (h1 : ∀ a n, |θ a n| ≤ 1) (unity : ∀ n, ∑ a, θ a n ^ 2 = 1) {γ : ℝ} (step : ∀ k ∈ s, ∀ n, ∑ a, (θ a (n + Finsupp.single k 1) - θ a n) ^ 2 ≤ γ ^ 2) :
    Sorts (law f R) hand (fun k => beside (g k)) (fun k => dim k (N k)) s (fun a => shade (θ a) (h1 a)) γ where
  real a := shade_star _ _
  all := by
    refine ContinuousLinearMap.ext fun x => same fun n => ?_
    rw [ContinuousLinearMap.sum_apply, at_sum, ContinuousLinearMap.one_apply]
    have e : ∀ a, shade (θ a) (h1 a) (shade (θ a) (h1 a) x) n = ((θ a n ^ 2 : ℝ) : ℂ) • x n := fun a => by
      rw [shade_at, shade_at, smul_smul, Complex.ofReal_pow, pow_two]
    simp only [ContinuousLinearMap.mul_apply, e]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, unity n, Complex.ofReal_one, one_smul]
  still a t x := weigh_law t x
  matter a k := weigh_beside (g k)
  strength a k := weigh_weigh
  slow k hk x := by simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply] using shade_slow θ h1 k (step k hk) x
  back k hk x := by simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, hand_take] using shade_back θ h1 k (step k hk) x

/-- **Matter in true light obeys Schrödinger's equation with a classical wave, if the strengths are sharp.** Matter exchanges quanta with the waves of `s` through the lowering operators of the field (`glow`). The law of light and matter together is `U`. The energy between them does not depend on time, and the state `Φ` never changes. In `Φ` the strength of each wave `k` of `s`, the root of its number of quanta in units of `√(N k)`, is the number `ρ k` up to `δ`.

Then `Φ` is a mixture of finitely many histories `χ j`, and at every time `t` up to `T`:

* In the history `j` the hand of the wave `k` points at `w j k`, turned at the frequency `f k` of the wave. So the wave goes on.
* The strength of the wave `k` stays `ρ k`.
* The mixture shows what `Φ` shows, for everything that leaves the reversed hands alone.
* The matter follows the law `m j` of the matter alone with the force `drive g _ s (fun k => ρ k * w j k)`. This is the force of the classical wave with the amplitude `ρ k * w j k`, in the same units as the strength.

No wave has to be far from empty: an empty wave has the strength zero and does nothing. `η` is at least every `√(1 / N k)`. With `ν = 2 T G L η`, the hands are sharp up to `y = 2 / √L + 2 ν`, the strengths up to `z = δ + L η + 2 ν`, and the matter follows its law up to `t · 2 G (y + z)`, all in the mean square over the histories. -/
theorem sharp_light [DecidableEq κ] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (hU : Evolves (law f R) U fun _ => glow g N s) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ)
    {L : ℕ} (hL : L ≠ 0) {η T : ℝ} (hη : ∀ k ∈ s, √(1 / N k) ≤ η) (n0 : 0 ≤ η) (T0 : 0 ≤ T) {ρ : κ → ℝ} (ρ1 : ∀ k, |ρ k| ≤ 1) {δ : ℝ} (d0 : 0 ≤ δ) (near : ∀ k ∈ s, ‖dim k (N k) Φ - (ρ k : ℂ) • Φ‖ ≤ δ)
    {G ν y z : ℝ} (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (hν : ν = T * (G * (2 * (L * η)))) (hy : y = 2 / √L + 2 * ν) (hz : z = δ + L * η + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ k ∈ s, ∑ j, ‖dim k (N k) (U t (χ j)) - (ρ k : ℂ) • U t (χ j)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : Field κ W →L[ℂ] Field κ W, (∀ k ∈ s, B * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * B) → ‖∑ j, ⟪U t (χ j), B (U t (χ j))⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive g (fun k => -f k) s fun k => ρ k * w j k)) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 := by
  have hS := true_strong (f := f) (R := R) g N s hη hU
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := hS.sharp n0 one rest hL le_rfl T0 (fun k _ => (norm_eq_zero.mpr (sub_eq_zero.mpr (dim_whole k (N k) Φ))).le) ρ1 d0 near ((Finset.sum_le_sum fun k _ => beside_norm _).trans hG) (hν.trans (by ring)) hy hz
  refine ⟨J, i, χ, w, w1, sum, fun t t0 tT => ?_⟩
  obtain ⟨a, c, d, e⟩ := all t t0 tT
  refine ⟨a, c, d, fun m hm => e (fun j => law f (m j)) fun j => ?_⟩
  have := carry (f := f) (hm j) (fun t => drive_le g _ s (fun k => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, w1, mul_one]; exact ρ1 k) t) fun t => by rw [beside_star, (hm j).sym]
  simpa only [beside_drive] using this

/-- **Matter in true light obeys Schrödinger's equation with a classical wave.** Matter exchanges quanta with the waves of `s` through the lowering operators of the field (`glow`). The law of light and matter together is `U`. The energy between them does not depend on time, and the state `Φ` never changes. Nothing is asked of the numbers of quanta in `Φ`.

A soft question sorts the patterns of quanta by the strengths of the waves. Its weights `θ a` share out every pattern (`unity`), they change by at most `γ` from one pattern to the next (`step`), and where `θ a` is not zero the strength of the wave `k` is `ρ a k` up to `σ` (`win`).

Then `Φ` is a mixture of finitely many histories `χ (j, a)`, and at every time `t` up to `T`:

* In the history `(j, a)` the hand of the wave `k` points at `w j k`, turned at the frequency `f k` of the wave.
* In the history `(j, a)` the strength of the wave `k` is `ρ a k`.
* The mixture shows of the matter what `Φ` shows.
* In the history `(j, a)` the matter follows the law `m (j, a)` of the matter alone with the force of the classical wave with the amplitudes `ρ a k * w j k`.

`η` is at least every `√(1 / N k)`. With `ν = 2 T G (L η + γ)`, the hands are sharp up to `y = 2 / √L + γ + 2 ν`, the strengths up to `z = σ + 2 ν`, and the matter follows its law up to `t · 2 G (y + z)`, all in the mean square over the histories. -/
theorem true_light [DecidableEq κ] {A : Type} [Fintype A] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (hU : Evolves (law f R) U fun _ => glow g N s) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ)
    {L : ℕ} (hL : L ≠ 0) {η T : ℝ} (hη : ∀ k ∈ s, √(1 / N k) ≤ η) (n0 : 0 ≤ η) (T0 : 0 ≤ T) (θ : A → (κ →₀ ℕ) → ℝ) (unity : ∀ n, ∑ a, θ a n ^ 2 = 1) {γ : ℝ} (c0 : 0 ≤ γ) (step : ∀ k ∈ s, ∀ n, ∑ a, (θ a (n + Finsupp.single k 1) - θ a n) ^ 2 ≤ γ ^ 2)
    {ρ : A → κ → ℝ} (ρ1 : ∀ a k, |ρ a k| ≤ 1) {σ : ℝ} (s0 : 0 ≤ σ) (win : ∀ a, ∀ k ∈ s, ∀ n, θ a n ≠ 0 → |root (N k) (n k) - ρ a k| ≤ σ)
    {G ν y z : ℝ} (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (hν : ν = T * (G * (2 * (L * η + γ)))) (hy : y = 2 / √L + γ + 2 * ν) (hz : z = σ + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J × A → Field κ W) (w : J → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ ∑ x, ‖χ x‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ k ∈ s, ∑ x, ‖hand k (U t (χ x)) - (w x.1 k * turn (-f k * t)) • U t (χ x)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ k ∈ s, ∑ x, ‖dim k (N k) (U t (χ x)) - (ρ x.2 k : ℂ) • U t (χ x)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : W →L[ℂ] W, ‖∑ x, ⟪U t (χ x), beside B (U t (χ x))⟫_ℂ - ⟪Φ, beside B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ m : J × A → ℝ → W ≃ₗᵢ[ℂ] W, (∀ x, Evolves R (m x) (drive g (fun k => -f k) s fun k => ρ x.2 k * w x.1 k)) → ∑ x, ‖U t (χ x) - law f (m x) t (χ x)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 := by
  have h1 : ∀ a n, |θ a n| ≤ 1 := fun a n => abs_le_of_unity (unity n) a
  have G0 : 0 ≤ G := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hG
  have ν0 : 0 ≤ ν := by rw [hν]; positivity
  have hS := true_strong (f := f) (R := R) g N s hη hU
  have hQ := sorts_light (f := f) (R := R) g N s θ h1 unity step
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := hS.matter hQ c0 n0 one rest hL le_rfl T0 (fun k _ => (norm_eq_zero.mpr (sub_eq_zero.mpr (dim_whole k (N k) Φ))).le) ρ1 s0 (fun a k hk x => shade_window (θ a) (h1 a) k (N k) (win a k hk) x) ((Finset.sum_le_sum fun k _ => beside_norm _).trans hG) (hν.trans (by ring)) hy hz
  refine ⟨J, i, χ, w, w1, sum, fun t t0 tT => ?_⟩
  obtain ⟨a, c, d, e⟩ := all t t0 tT
  refine ⟨a, c, fun B => ?_, fun m hm => e (fun x => law f (m x)) fun x => ?_⟩
  · exact (d (beside B) (fun k _ => by rw [hand_take]; exact (beside_put _ _).eq) fun a => (weigh_beside B).symm).trans (mul_le_mul_of_nonneg_left (beside_norm B) (by positivity))
  · have := carry (f := f) (hm x) (fun t => drive_le g _ s (fun k => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, w1, mul_one]; exact ρ1 x.2 k) t) fun t => by rw [beside_star, (hm x).sym]
    simpa only [beside_drive] using this

end light

section hats

/-- A number, kept between zero and one. -/
noncomputable def clamp (u : ℝ) : ℝ := max 0 (min 1 u)

theorem clamp_mono {u v : ℝ} (h : u ≤ v) : clamp u ≤ clamp v := max_le_max le_rfl (min_le_min le_rfl h)

theorem clamp_low {u : ℝ} (h : u ≤ 0) : clamp u = 0 := by rw [clamp, min_eq_right (h.trans zero_le_one), max_eq_left h]

theorem clamp_high {u : ℝ} (h : 1 ≤ u) : clamp u = 1 := by rw [clamp, min_eq_left h, max_eq_right zero_le_one]

theorem clamp_mid {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : clamp u = u := by rw [clamp, min_eq_right h1, max_eq_right h0]

/-- **A hat.** It is one at `a` and zero outside `a - 1` and `a + 1`, and it is straight in between. -/
noncomputable def hat (a : ℕ) (u : ℝ) : ℝ := clamp (u - a + 1) - clamp (u - a)

theorem hat_nonneg (a : ℕ) (u : ℝ) : 0 ≤ hat a u := sub_nonneg.mpr (clamp_mono (by linarith))

theorem hat_far {a : ℕ} {u : ℝ} (h : hat a u ≠ 0) : |u - a| ≤ 1 := by
  by_contra c
  rw [abs_le, not_and_or, not_le, not_le] at c
  rcases c with c | c
  · have h1 : clamp (u - a + 1) = 0 := clamp_low (by linarith)
    have h2 : clamp (u - a) = 0 := clamp_low (by linarith)
    exact h (by rw [hat, h1, h2, sub_zero])
  · have h1 : clamp (u - a + 1) = 1 := clamp_high (by linarith)
    have h2 : clamp (u - a) = 1 := clamp_high (by linarith)
    exact h (by rw [hat, h1, h2, sub_self])

/-- The hats with the tops at `0, 1, …, m` add up to one between `0` and `m`. -/
theorem hat_sum (m : ℕ) {u : ℝ} (u0 : 0 ≤ u) (um : u ≤ m) : ∑ a ∈ Finset.range (m + 1), hat a u = 1 := by
  have e : ∀ a : ℕ, hat a u = clamp (u - (a : ℕ) + 1) - clamp (u - ((a + 1 : ℕ) : ℝ) + 1) := fun a => by
    rw [hat, show u - ((a + 1 : ℕ) : ℝ) + 1 = u - a by push_cast; ring]
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_range_sub' (fun a : ℕ => clamp (u - (a : ℕ) + 1))]
  have h1 : clamp (u - ((0 : ℕ) : ℝ) + 1) = 1 := clamp_high (by push_cast; linarith)
  have h2 : clamp (u - ((m + 1 : ℕ) : ℝ) + 1) = 0 := clamp_low (by push_cast; linarith)
  rw [h1, h2, sub_zero]

theorem clamp_sum (m : ℕ) {u : ℝ} (u0 : 0 ≤ u) : ∑ a ∈ Finset.range (m + 1), clamp (u - a) = min u (m + 1) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one, Nat.cast_zero, sub_zero, zero_add]
    rcases le_total u 1 with h | h
    · rw [clamp_mid u0 h, min_eq_left h]
    · rw [clamp_high h, min_eq_right h]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rcases le_total u (m + 1) with h | h
    · have c : clamp (u - (m + 1)) = 0 := clamp_low (by linarith)
      rw [c, min_eq_left h, min_eq_left (by linarith), add_zero]
    · rcases le_total u (m + 1 + 1) with h' | h'
      · have c : clamp (u - (m + 1)) = u - (m + 1) := clamp_mid (by linarith) (by linarith)
        rw [c, min_eq_right h, min_eq_left h']
        ring
      · have c : clamp (u - (m + 1)) = 1 := clamp_high (by linarith)
        rw [c, min_eq_right h, min_eq_right h']

theorem min_step {u v c : ℝ} (h : u ≤ v) : min v c - min u c ≤ v - u := by
  rcases le_total v c with a | a
  · rw [min_eq_left a, min_eq_left (h.trans a)]
  · rcases le_total u c with b | b
    · rw [min_eq_right a, min_eq_left b]
      linarith
    · rw [min_eq_right a, min_eq_right b]
      linarith

/-- **All hats together change slowly.** -/
theorem hat_step (m : ℕ) {u v : ℝ} (u0 : 0 ≤ u) (h : u ≤ v) : ∑ a ∈ Finset.range (m + 1), |hat a v - hat a u| ≤ 2 * (v - u) := by
  have e : ∀ a : ℕ, |hat a v - hat a u| ≤ (clamp (v + 1 - a) - clamp (u + 1 - a)) + (clamp (v - a) - clamp (u - a)) := fun a => by
    have p1 : clamp (u + 1 - a) ≤ clamp (v + 1 - a) := clamp_mono (by linarith)
    have p2 : clamp (u - a) ≤ clamp (v - a) := clamp_mono (by linarith)
    have e1 : hat a v = clamp (v + 1 - a) - clamp (v - a) := by rw [hat, show v - (a : ℝ) + 1 = v + 1 - a by ring]
    have e2 : hat a u = clamp (u + 1 - a) - clamp (u - a) := by rw [hat, show u - (a : ℝ) + 1 = u + 1 - a by ring]
    rw [e1, e2, abs_le]
    constructor <;> linarith
  refine (Finset.sum_le_sum fun a _ => e a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, clamp_sum m (by linarith : 0 ≤ v + 1), clamp_sum m (by linarith : 0 ≤ u + 1), clamp_sum m (u0.trans h), clamp_sum m u0]
  linarith [min_step (c := (m : ℝ) + 1) (add_le_add_right h 1), min_step (c := (m : ℝ) + 1) h]

theorem sqrt_sub_sq {p q : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q) : (√p - √q) ^ 2 ≤ |p - q| := by
  have h : |√p - √q| ≤ √p + √q := by
    rw [abs_le]
    constructor <;> linarith [Real.sqrt_nonneg p, Real.sqrt_nonneg q]
  have e : p - q = (√p - √q) * (√p + √q) := by
    calc p - q = √p ^ 2 - √q ^ 2 := by rw [Real.sq_sqrt p0, Real.sq_sqrt q0]
      _ = (√p - √q) * (√p + √q) := by ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q)), ← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- The roots of the hats, squared, add up to one. -/
theorem hat_row (m : ℕ) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : ∑ j : Fin (m + 1), √(hat j (m * x)) ^ 2 = 1 := by
  simp only [Real.sq_sqrt (hat_nonneg _ _)]
  rw [Fin.sum_univ_eq_sum_range (fun a => hat a (m * x)) (m + 1)]
  exact hat_sum m (mul_nonneg (Nat.cast_nonneg m) x0) (mul_le_of_le_one_right (Nat.cast_nonneg m) x1)

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Weights that share out each of several things share out all of them together. -/
theorem prod_unity (F : ι → α → ℝ) (h : ∀ k, ∑ j, F k j ^ 2 = 1) : ∑ a : ι → α, (∏ k, F k (a k)) ^ 2 = 1 := by
  simp only [← Finset.prod_pow]
  exact (Fintype.prod_sum fun k j => F k j ^ 2).symm.trans (Finset.prod_eq_one fun k _ => h k)

/-- If only the weights of one thing change, the weights of all together change as much as these. -/
theorem prod_step (F F' : ι → α → ℝ) (i : ι) (same : ∀ k, k ≠ i → F' k = F k) (h : ∀ k, ∑ j, F k j ^ 2 = 1) : ∑ a : ι → α, (∏ k, F' k (a k) - ∏ k, F k (a k)) ^ 2 = ∑ j, (F' i j - F i j) ^ 2 := by
  set D : ι → α → ℝ := Function.update F i (fun j => F' i j - F i j) with hD
  have Di : D i = fun j => F' i j - F i j := Function.update_self _ _ _
  have Dk : ∀ k ∈ Finset.univ.erase i, D k = F k := fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  have e : ∀ a : ι → α, (∏ k, F' k (a k) - ∏ k, F k (a k)) ^ 2 = ∏ k, D k (a k) ^ 2 := fun a => by
    have p : ∏ k ∈ Finset.univ.erase i, F' k (a k) = ∏ k ∈ Finset.univ.erase i, F k (a k) := Finset.prod_congr rfl fun k hk => by rw [same k (Finset.ne_of_mem_erase hk)]
    have q : ∏ k ∈ Finset.univ.erase i, D k (a k) = ∏ k ∈ Finset.univ.erase i, F k (a k) := Finset.prod_congr rfl fun k hk => by rw [Dk k hk]
    rw [Finset.prod_pow, ← Finset.mul_prod_erase Finset.univ (fun k => D k (a k)) (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (fun k => F' k (a k)) (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (fun k => F k (a k)) (Finset.mem_univ i), p, q, Di]
    ring
  have one : ∏ k ∈ Finset.univ.erase i, ∑ j, D k j ^ 2 = 1 := Finset.prod_eq_one fun k hk => by rw [Dk k hk]; exact h k
  rw [Finset.sum_congr rfl fun a _ => e a, ← Fintype.prod_sum fun k j => D k j ^ 2, ← Finset.mul_prod_erase Finset.univ (fun k => ∑ j, D k j ^ 2) (Finset.mem_univ i), one, mul_one, Di]

end hats

section panes
variable {κ : Type*} (N : κ → ℕ) (s : Finset κ) (m : ℕ)

/-- **A soft window for the strengths of all waves of `s`.** The strength of each wave is between zero and one. For each wave of `s` the answer `a` names one of the numbers `0, 1 / m, …, 1`, and the weight is the product of the roots of the hats around these numbers. -/
noncomputable def pane (a : Fin s.card → Fin (m + 1)) (n : κ →₀ ℕ) : ℝ := ∏ i, √(hat (a i) (m * root (N (s.equivFin.symm i)) (n (s.equivFin.symm i))))

/-- The strength that the answer `a` names for the wave `k`. -/
noncomputable def level [DecidableEq κ] (a : Fin s.card → Fin (m + 1)) (k : κ) : ℝ := if h : k ∈ s then ((a (s.equivFin ⟨k, h⟩) : ℕ) : ℝ) / m else 0

theorem level_bounds [DecidableEq κ] (a : Fin s.card → Fin (m + 1)) (k : κ) : 0 ≤ level s m a k ∧ level s m a k ≤ 1 := by
  unfold level
  split_ifs with h
  · exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp (a (s.equivFin ⟨k, h⟩)).isLt) (Nat.cast_nonneg m)⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- The windows share out every pattern. -/
theorem pane_unity (n : κ →₀ ℕ) : ∑ a, pane N s m a n ^ 2 = 1 :=
  prod_unity (fun i (j : Fin (m + 1)) => √(hat j (m * root (N (s.equivFin.symm i)) (n (s.equivFin.symm i))))) fun _ => hat_row m (root_nonneg _ _) (root_le_one _ _)

/-- **The windows change slowly.** One more quantum in the wave `k` changes them by at most `2 m √(1 / N k)` in the sum of the squares. -/
theorem pane_step [DecidableEq κ] {k : κ} (hk : k ∈ s) (n : κ →₀ ℕ) : ∑ a, (pane N s m a (n + Finsupp.single k 1) - pane N s m a n) ^ 2 ≤ 2 * m * √(1 / N k) := by
  have same : ∀ i, i ≠ s.equivFin ⟨k, hk⟩ → (fun j : Fin (m + 1) => √(hat j (m * root (N (s.equivFin.symm i)) ((n + Finsupp.single k 1 : κ →₀ ℕ) (s.equivFin.symm i))))) = fun j : Fin (m + 1) => √(hat j (m * root (N (s.equivFin.symm i)) (n (s.equivFin.symm i)))) := fun i hi => by
    have ne : k ≠ (s.equivFin.symm i : κ) := fun e => hi ((Equiv.apply_eq_iff_eq_symm_apply s.equivFin).mpr (Subtype.ext e)).symm
    rw [Finsupp.add_apply, Finsupp.single_apply, if_neg ne, add_zero]
  have st := prod_step (fun i (j : Fin (m + 1)) => √(hat j (m * root (N (s.equivFin.symm i)) (n (s.equivFin.symm i))))) (fun i (j : Fin (m + 1)) => √(hat j (m * root (N (s.equivFin.symm i)) ((n + Finsupp.single k 1 : κ →₀ ℕ) (s.equivFin.symm i))))) (s.equivFin ⟨k, hk⟩) same fun _ => hat_row m (root_nonneg _ _) (root_le_one _ _)
  refine (le_of_eq st).trans ?_
  simp only [Equiv.symm_apply_apply, Finsupp.add_apply, Finsupp.single_eq_same]
  have lo : root (N k) (n k) ≤ root (N k) (n k + 1) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast (min_le_min_right (N k) (Nat.le_add_right (n k) 1))) (Nat.cast_nonneg _))
  have hi := root_step (N k) (n k) 1
  rw [abs_of_nonneg (sub_nonneg.mpr lo), Nat.cast_one] at hi
  refine (Finset.sum_le_sum fun j _ => sqrt_sub_sq (hat_nonneg _ _) (hat_nonneg _ _)).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun a => |hat a (m * root (N k) (n k + 1)) - hat a (m * root (N k) (n k))|) (m + 1)]
  refine (hat_step m (mul_nonneg (Nat.cast_nonneg m) (root_nonneg _ _)) (mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg m))).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) m)]

/-- **Where a window is not zero, the strengths are those that its answer names,** up to `1 / m`. -/
theorem pane_win [DecidableEq κ] (hm : m ≠ 0) (a : Fin s.card → Fin (m + 1)) {k : κ} (hk : k ∈ s) (n : κ →₀ ℕ) (h : pane N s m a n ≠ 0) : |root (N k) (n k) - level s m a k| ≤ 1 / m := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  unfold pane at h
  have f := Finset.prod_ne_zero_iff.mp h (s.equivFin ⟨k, hk⟩) (Finset.mem_univ _)
  simp only [Equiv.symm_apply_apply] at f
  have far := hat_far (a := a (s.equivFin ⟨k, hk⟩)) (u := m * root (N k) (n k)) fun z => f (by rw [z, Real.sqrt_zero])
  have e : root (N k) (n k) - level s m a k = (m * root (N k) (n k) - (a (s.equivFin ⟨k, hk⟩) : ℕ)) / m := by
    rw [level, dif_pos hk]
    field_simp
  rw [e, abs_div, abs_of_pos m0]
  exact div_le_div_of_nonneg_right far m0.le

end panes

section any
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- **Matter in true light obeys Schrödinger's equation with a classical wave: every state that never changes.** Matter exchanges quanta with the waves of `s` through the lowering operators of the field (`glow`), in units of `√(N k)` and capped at `N k` quanta. The law of light and matter together is `U`. The energy between them does not depend on time, and the state `Φ` never changes. Nothing else is asked of `Φ`.

Choose a number `L` of steps and a number `m` of levels of strength. Then `Φ` is a mixture of finitely many histories `χ j`, and at every time `t` up to `T`:

* In the history `j` the hand of the wave `k` points at `w j k`, turned at the frequency `f k` of the wave.
* In the history `j` the strength of the wave `k`, the root of its number of quanta in units of `√(N k)`, is the number `ρ j k` between zero and one.
* The mixture shows of the matter what `Φ` shows.
* In the history `j` the matter follows the law `μ j` of the matter alone with the force of the classical wave with the amplitudes `ρ j k * w j k`.

`η` is at least every `√(1 / N k)`. With `γ = √(2 m η)` and `ν = 2 T G (L η + γ)`, the hands are sharp up to `y = 2 / √L + γ + 2 ν`, the strengths up to `z = 1 / m + 2 ν`, and the matter follows its law up to `t · 2 G (y + z)`, all in the mean square over the histories. All of this is small if `L` and `m` are large and `η` is much smaller than `1 / L` and `1 / m`. -/
theorem any_light [DecidableEq κ] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (hU : Evolves (law f R) U fun _ => glow g N s) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ)
    {L : ℕ} (hL : L ≠ 0) {m : ℕ} (hm : m ≠ 0) {η T : ℝ} (hη : ∀ k ∈ s, √(1 / N k) ≤ η) (n0 : 0 ≤ η) (T0 : 0 ≤ T)
    {G γ ν y z : ℝ} (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (hγ : γ = √(2 * m * η)) (hν : ν = T * (G * (2 * (L * η + γ)))) (hy : y = 2 / √L + γ + 2 * ν) (hz : z = 1 / m + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), (∀ j k, ‖w j k‖ = 1) ∧ (∀ j k, 0 ≤ ρ j k ∧ ρ j k ≤ 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ k ∈ s, ∑ j, ‖dim k (N k) (U t (χ j)) - (ρ j k : ℂ) • U t (χ j)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : W →L[ℂ] W, ‖∑ j, ⟪U t (χ j), beside B (U t (χ j))⟫_ℂ - ⟪Φ, beside B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ μ : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (μ j) (drive g (fun k => -f k) s fun k => ρ j k * w j k)) → ∑ j, ‖U t (χ j) - law f (μ j) t (χ j)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have γ0 : 0 ≤ γ := by rw [hγ]; exact Real.sqrt_nonneg _
  have γ2 : γ ^ 2 = 2 * m * η := by rw [hγ, Real.sq_sqrt (by positivity)]
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := true_light (A := Fin s.card → Fin (m + 1)) g N s hU one rest hL hη n0 T0 (pane N s m) (pane_unity N s m) γ0 (fun k hk n => (pane_step N s m hk n).trans (by rw [γ2]; exact mul_le_mul_of_nonneg_left (hη k hk) (by positivity))) (ρ := level s m) (fun a k => abs_le.mpr ⟨by linarith [(level_bounds s m a k).1], (level_bounds s m a k).2⟩) (σ := 1 / m) (by positivity) (fun a k hk n h => pane_win N s m hm a hk n h) hG hν hy hz
  exact ⟨J × (Fin s.card → Fin (m + 1)), inferInstance, χ, fun x => w x.1, fun x => level s m x.2, fun x k => w1 x.1 k, fun x k => level_bounds s m x.2 k, sum, all⟩

omit [Countable κ] [CompleteSpace W] in
/-- There are numbers `L` and `m` for which all errors of `any_light` are small, if `N₀` is large. -/
theorem errors_small {T G ε : ℝ} (G0 : 0 ≤ G) (e0 : 0 < ε) : ∃ L m N₀ : ℕ, L ≠ 0 ∧ m ≠ 0 ∧ N₀ ≠ 0 ∧ 2 / √(L : ℝ) + √(2 * m * √(1 / N₀)) + 2 * (T * (G * (2 * (L * √(1 / N₀) + √(2 * m * √(1 / N₀)))))) ≤ ε ∧ 1 / (m : ℝ) + 2 * (T * (G * (2 * (L * √(1 / N₀) + √(2 * m * √(1 / N₀)))))) ≤ ε ∧ 2 * (T * (G * (2 * (L * √(1 / N₀) + √(2 * m * √(1 / N₀)))))) ≤ ε ∧
    2 * G * ((2 / √(L : ℝ) + √(2 * m * √(1 / N₀)) + 2 * (T * (G * (2 * (L * √(1 / N₀) + √(2 * m * √(1 / N₀))))))) + (1 / (m : ℝ) + 2 * (T * (G * (2 * (L * √(1 / N₀) + √(2 * m * √(1 / N₀)))))))) ≤ ε := by
  obtain ⟨c, c0, c3, cG⟩ : ∃ c : ℝ, 0 < c ∧ 3 * c ≤ ε ∧ 10 * G * c ≤ ε := by
    refine ⟨ε / (3 + 10 * G), by positivity, ?_, ?_⟩
    · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg G0 e0.le]
    · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg G0 e0.le]
  obtain ⟨L, hL⟩ := exists_nat_gt ((2 / c) ^ 2)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  have L0 : (0 : ℝ) < L := lt_of_le_of_lt (sq_nonneg _) hL
  have m0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hL' : 2 / √(L : ℝ) ≤ c := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr L0), ← div_le_iff₀' c0]
    exact Real.le_sqrt_of_sq_le hL.le
  have hm' : 1 / (m : ℝ) ≤ c := by
    rw [div_le_iff₀ m0, ← div_le_iff₀' c0]; exact hm.le
  have c1 : Continuous fun η : ℝ => √(2 * m * η) := by fun_prop
  have c2 : Continuous fun η : ℝ => 2 * (T * (G * (2 * (L * η + √(2 * m * η))))) := by fun_prop
  have near1 : ∀ᶠ η in nhds (0 : ℝ), √(2 * m * η) < c := c1.continuousAt.eventually_lt continuousAt_const (by simpa using c0)
  have near2 : ∀ᶠ η in nhds (0 : ℝ), 2 * (T * (G * (2 * (L * η + √(2 * m * η))))) < c := c2.continuousAt.eventually_lt continuousAt_const (by simpa using c0)
  obtain ⟨d, d0, hd⟩ := Metric.eventually_nhds_iff.mp (near1.and near2)
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / d) ^ 2)
  have N0 : (0 : ℝ) < N := lt_of_le_of_lt (sq_nonneg _) hN
  have small : √(1 / (N : ℝ)) < d := by
    rw [Real.sqrt_lt' d0, div_lt_iff₀ N0, ← div_lt_iff₀' (by positivity)]
    simpa [div_pow] using hN
  obtain ⟨a, b⟩ := hd (y := √(1 / (N : ℝ))) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]; exact small)
  refine ⟨L, m, N, by exact_mod_cast L0.ne', by exact_mod_cast m0.ne', by exact_mod_cast N0.ne', by linarith, by linarith, by linarith, ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left (show _ ≤ 5 * c by linarith) (by positivity)) (by linarith)

/-- **Matter in true light, without error in the limit of many quanta.** Fix a time `T`, a strength `G` of the interaction and an error `ε`. Then there is a number `N₀` such that the following holds for every state `Φ` of light and matter that never changes, if the waves are measured in units of at least `N₀` quanta (`N k ≥ N₀`, and the cap at `N k`), with an interaction of the strength at most `G` in these units. The state is a mixture of finitely many histories. In each of them every wave has a phase and an amplitude, and the phase goes on at the frequency of the wave. The matter in the history obeys Schrödinger's equation with the force of this classical wave. All errors are at most `ε` in the mean square over the histories, at every time up to `T`; for the matter it is `t ε`. -/
theorem true_limit [DecidableEq κ] {T G ε : ℝ} (T0 : 0 ≤ T) (G0 : 0 ≤ G) (e0 : 0 < ε) : ∃ N₀ : ℕ, ∀ (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ W),
    (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → ∑ k ∈ s, ‖g k‖ ≤ G →
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), (∀ j k, ‖w j k‖ = 1) ∧ (∀ j k, 0 ≤ ρ j k ∧ ρ j k ≤ 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ ε ^ 2) ∧
      (∀ k ∈ s, ∑ j, ‖dim k (N k) (U t (χ j)) - (ρ j k : ℂ) • U t (χ j)‖ ^ 2 ≤ ε ^ 2) ∧
      (∀ B : W →L[ℂ] W, ‖∑ j, ⟪U t (χ j), beside B (U t (χ j))⟫_ℂ - ⟪Φ, beside B Φ⟫_ℂ‖ ≤ ε * ‖B‖) ∧
      ∀ μ : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (μ j) (drive g (fun k => -f k) s fun k => ρ j k * w j k)) → ∑ j, ‖U t (χ j) - law f (μ j) t (χ j)‖ ^ 2 ≤ (t * ε) ^ 2 := by
  obtain ⟨L, m, N₀, hL, hm, h0, b1, b2, b3, b4⟩ := errors_small (T := T) G0 e0
  refine ⟨N₀, fun f R U g N s Φ hU one rest big hG => ?_⟩
  have p0 : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hη : ∀ k ∈ s, √(1 / (N k : ℝ)) ≤ √(1 / (N₀ : ℝ)) := fun k hk =>
    Real.sqrt_le_sqrt (one_div_le_one_div_of_le p0 (by exact_mod_cast big k hk))
  obtain ⟨J, i, χ, w, ρ, w1, ρ1, sum, all⟩ := any_light g N s hU one rest hL hm hη (Real.sqrt_nonneg _) T0 hG rfl rfl rfl rfl
  refine ⟨J, i, χ, w, ρ, w1, ρ1, sum, fun t t0 tT => ?_⟩
  obtain ⟨a, b, c, d⟩ := all t t0 tT
  refine ⟨fun k hk => (a k hk).trans (pow_le_pow_left₀ (by positivity) b1 2), fun k hk => (b k hk).trans (pow_le_pow_left₀ (by positivity) b2 2), fun B => (c B).trans (mul_le_mul_of_nonneg_right b3 (norm_nonneg _)), fun μ hμ => (d μ hμ).trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left b4 t0) 2)⟩

end any

#print axioms weigh_only
#print axioms weigh_star
#print axioms weigh_law
#print axioms weigh_beside
#print axioms weigh_weigh
#print axioms shade_at
#print axioms shade_star
#print axioms dim_star
#print axioms sum_at_le
#print axioms shade_slow
#print axioms shade_back
#print axioms shade_window
#print axioms abs_le_of_unity
#print axioms glow_pull
#print axioms drive_le
#print axioms true_strong
#print axioms sorts_light
#print axioms sharp_light
#print axioms true_light
#print axioms clamp_mono
#print axioms clamp_low
#print axioms clamp_high
#print axioms clamp_mid
#print axioms hat_nonneg
#print axioms hat_far
#print axioms hat_sum
#print axioms clamp_sum
#print axioms min_step
#print axioms hat_step
#print axioms sqrt_sub_sq
#print axioms hat_row
#print axioms prod_unity
#print axioms prod_step
#print axioms level_bounds
#print axioms pane_unity
#print axioms pane_step
#print axioms pane_win
#print axioms any_light
#print axioms errors_small
#print axioms true_limit
end Truelight
