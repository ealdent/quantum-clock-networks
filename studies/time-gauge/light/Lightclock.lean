import Asklight
import Courses
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Group.FunctionSeries

/- **Time out of a state that solves an equation without time.** Take matter and light with finitely many waves. The matter has any law `R` of its own, and acts on each wave by any bounded operator, with the true strength of light. `Timeless` is the equation "energy times state = `E` times state" for the whole. There is no time in it: `R` only stands for the energy of the matter, in the form that also covers an energy without a bound.

Ask for the amplitude and phase of each wave. **Then the matter obeys Schrödinger's equation in the classical light that is found, with the phase of the light as the time** (`light_course`). This holds for every solution. The error is the rest of `Asklight`. Its mean square is at most the sum of the squares of the strengths of single quanta. It does not depend on the number of the waves, on the numbers of quanta, or on the state. -/
namespace Lightclock
open MeasureTheory Filter Topology Fading Portrait Powers Rowsum Askall Asklight Courses OneTime ContinuousLinearMap
open Waveclocks (energy)
open scoped ComplexConjugate Nat InnerProductSpace

/-- The derivative of a sum of functions, if the derivatives have a common bound with a finite sum. -/
theorem slopes_add {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {G G' : I → ℝ → V} {u : I → ℝ} (hu : Summable u) (hG : ∀ i t, HasDerivAt (G i) (G' i t) t) (hG' : ∀ i t, ‖G' i t‖ ≤ u i) (h0 : ∀ t, Summable fun i => G i t) (t : ℝ) :
    HasDerivAt (fun t => ∑' i, G i t) (∑' i, G' i t) t := by
  have at_t : ∀ i, dslope (G i) t t = G' i t := fun i => by rw [dslope_same, (hG i t).deriv]
  have flows : Continuous fun s => ∑' i, dslope (G i) t s := by
    refine continuous_tsum (u := u) (fun i => ?_) hu fun i s => ?_
    · rw [← continuousOn_univ, continuousOn_dslope Filter.univ_mem]
      exact ⟨fun x _ => (hG i x).continuousAt.continuousWithinAt, (hG i t).differentiableAt⟩
    · by_cases h : s = t
      · rw [h, at_t]
        exact hG' i t
      · rw [dslope_of_ne _ h, slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h)), mul_comm]
        exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := G i) (f' := G' i) (C := u i) (s := Set.univ) (fun x _ => (hG i x).hasDerivWithinAt) (fun x _ => hG' i x) convex_univ (Set.mem_univ t) (Set.mem_univ s)
  rw [hasDerivAt_iff_tendsto_slope]
  have lim := (flows.tendsto t).mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
  simp only [at_t] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have e : ∀ i, dslope (G i) t s = slope (G i) t s := fun i => dslope_of_ne _ hs
  simp only [e, slope_def_module]
  rw [← ((h0 s).tsum_sub (h0 t)), tsum_const_smul'']

variable {κ : Type*} [Fintype κ]

/-- The classical light after the time `t`: the phase of each wave has turned with its frequency. -/
noncomputable def turned (f : κ → ℝ) (t : ℝ) (z : κ → ℂ) : κ → ℂ := fun k => turn (-f k * t) * z k

omit [Fintype κ] in
theorem turned_zero (f : κ → ℝ) (z : κ → ℂ) : turned f 0 z = z := funext fun k => by simp [turned, turn]

omit [Fintype κ] in
theorem turned_add (f : κ → ℝ) (s t : ℝ) (z : κ → ℂ) : turned f (s + t) z = turned f s (turned f t z) := funext fun k => by
  rw [turned, turned, turned, ← mul_assoc, mul_add, turn_add, mul_comm (turn (-f k * t))]

/-- Turning by a number of size one keeps the area. -/
theorem spin_keeps {c : ℂ} (hc : ‖c‖ = 1) : MeasurePreserving (fun z : ℂ => c * z) volume volume := by
  have c0 : c * conj c = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  let e : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z => c * z
      invFun := fun z => conj c * z
      map_add' := fun x y => mul_add c x y
      map_smul' := fun r x => by simp only [Complex.real_smul, RingHom.id_apply]; ring
      left_inv := fun z => by show conj c * (c * z) = z; rw [← mul_assoc, mul_comm (conj c), c0, one_mul]
      right_inv := fun z => by show c * (conj c * z) = z; rw [← mul_assoc, c0, one_mul]
      norm_map' := fun z => by show ‖c * z‖ = ‖z‖; rw [norm_mul, hc, one_mul] }
  exact e.measurePreserving

theorem turned_keeps (f : κ → ℝ) (t : ℝ) : MeasurePreserving (turned f t) (area κ) (area κ) :=
  (volume_preserving_pi fun k => spin_keeps (turn_norm (-f k * t))).smul_measure _

theorem turned_square (f : κ → ℝ) (t : ℝ) (z : κ → ℂ) : square (turned f t z) = square z := by
  rw [square, square]
  exact Finset.sum_congr rfl fun k _ => by rw [turned, norm_mul, turn_norm, one_mul]

/-- What a pattern contributes turns with the energy of the pattern. -/
theorem amp_turned (f : κ → ℝ) (t : ℝ) (n : κ →₀ ℕ) (z : κ → ℂ) : amp n (turned f t z) = turn (energy f n * t) * amp n z := by
  have h : ∏ k, conj (turn (-f k * t)) ^ n k = turn (energy f n * t) := by
    have e : ∀ k, conj (turn (-f k * t)) ^ n k = Complex.exp ((n k * f k * t : ℝ) * Complex.I) := fun k => by
      rw [turn, ← Complex.exp_conj, ← Complex.exp_nat_mul]
      congr 1
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [Finset.prod_congr rfl fun k _ => e k, ← Complex.exp_sum, turn, energy, Finsupp.sum_fintype _ _ (by simp)]
    congr 1
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [amp, amp, turned_square, ← h]
  have m : mon 0 n (turned f t z) = (∏ k, conj (turn (-f k * t)) ^ n k) * mon 0 n z := by
    simp only [mon, turned, map_mul, mul_pow, Finset.prod_mul_distrib, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
  rw [m]
  ring

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The equation without time.** It says that the energy of the light, the energy of the matter and the interaction, applied to the state `Φ`, together give `E` times `Φ`, for each pattern `n` of the quanta. The energy `h` of the matter appears through its law `R t = exp (- i h t)`: if `Φ n` is in the domain of `h`, the condition says `(energy f n + h) Φ n + acts A Φ n = E Φ n`. -/
def Timeless (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (A : κ → W →L[ℂ] W) (E : ℝ) (Φ : (κ →₀ ℕ) → W) : Prop :=
  ∀ n s, HasDerivAt (fun s => turn ((energy f n - E) * s) • (R s).symm (Φ n)) (-Complex.I • turn ((energy f n - E) * s) • (R s).symm (acts A Φ n)) s

theorem products {I : Type*} {a b : I → ℝ} (ha : Summable fun i => a i ^ 2) (hb : Summable fun i => b i ^ 2) (a0 : ∀ i, 0 ≤ a i) (b0 : ∀ i, 0 ≤ b i) : Summable fun i => a i * b i :=
  (ha.add hb).of_nonneg_of_le (fun i => mul_nonneg (a0 i) (b0 i)) fun i => by nlinarith [sq_nonneg (a i - b i), sq_nonneg (a i), sq_nonneg (b i)]

variable [DecidableEq κ]

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- One term of the interaction, with all patterns added up. -/
theorem term_in {Φ : (κ →₀ ℕ) → W} (hΦ : Summable fun n => ‖Φ n‖ ^ 2) (k : κ) (z : κ → ℂ) : Summable fun n => ‖amp n z‖ * (√(n k) * ‖Φ (n - Finsupp.single k 1)‖) := by
  refine ((raise_one k).summable_iff fun n hn => ?_).mp ?_
  · rw [not_raised hn]
    simp
  · refine ((products (amp_adds z) hΦ (fun _ => norm_nonneg _) fun _ => norm_nonneg _).mul_left ‖z k‖).congr fun n => ?_
    simp only [Function.comp_apply]
    have e := congrArg norm (amp_more k n z)
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at e
    rw [raised, add_tsub_cancel_right]
    linear_combination (-‖Φ n‖) * e

omit [InnerProductSpace ℂ W] [CompleteSpace W] [DecidableEq κ] in
theorem term_out {Φ : (κ →₀ ℕ) → W} (hΦ : Summable fun n => ‖Φ n‖ ^ 2) (k : κ) (z : κ → ℂ) : Summable fun n => ‖amp n z‖ * (√(n k + 1 : ℕ) * ‖Φ (n + Finsupp.single k 1)‖) := by
  refine ((products (down_adds k z) hΦ (fun _ => norm_nonneg _) fun _ => norm_nonneg _).comp_injective (raise_one k)).congr fun n => ?_
  simp only [Function.comp_apply]
  rw [down_more, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  ring

omit [DecidableEq κ] in
theorem acts_size (A : κ → W →L[ℂ] W) (Φ : (κ →₀ ℕ) → W) (n : κ →₀ ℕ) : ‖acts A Φ n‖ ≤ ∑ k, ‖A k‖ * (√(n k) * ‖Φ (n - Finsupp.single k 1)‖ + √(n k + 1 : ℕ) * ‖Φ (n + Finsupp.single k 1)‖) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_add_le _ _).trans ?_)
  have a := (A k).le_opNorm (Φ (n - Finsupp.single k 1))
  have b := (adjoint (A k)).le_opNorm (Φ (n + Finsupp.single k 1))
  rw [LinearIsometryEquiv.norm_map] at b
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have a' := mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg (n k : ℝ))
  have b' := mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg ((n k + 1 : ℕ) : ℝ))
  linarith

theorem acts_adds (A : κ → W →L[ℂ] W) {Φ : (κ →₀ ℕ) → W} (hΦ : Summable fun n => ‖Φ n‖ ^ 2) (z : κ → ℂ) : Summable fun n => ‖amp n z‖ * ‖acts A Φ n‖ := by
  refine (summable_sum (s := Finset.univ) fun k _ => ((term_in hΦ k z).add (term_out hΦ k z)).mul_left ‖A k‖).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  refine (mul_le_mul_of_nonneg_left (acts_size A Φ n) (norm_nonneg _)).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The matter follows the light.** Along the course of the light that begins at `z`, the state of the matter that is found obeys Schrödinger's equation with the classical force of this light, and the rest. -/
theorem follows {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A : κ → W →L[ℂ] W} {E : ℝ} {Φ : (κ →₀ ℕ) → W} (hΦ : Summable fun n => ‖Φ n‖ ^ 2) (h : Timeless f R A E Φ) (z : κ → ℂ) (t : ℝ) :
    HasDerivAt (fun t => (R t).symm (along (turned f) (seen Φ) E z t)) (-Complex.I • (R t).symm (push A (turned f t z) (along (turned f) (seen Φ) E z t) + turn (-E * t) • rest A Φ (turned f t z))) t := by
  have phase : ∀ n t, turn (-E * t) * amp n (turned f t z) = amp n z * turn ((energy f n - E) * t) := fun n t => by
    rw [amp_turned, show (energy f n - E) * t = energy f n * t + -E * t by ring, turn_add]
    ring
  have whole : ∀ t, HasSum (fun n => amp n z • turn ((energy f n - E) * t) • (R t).symm (Φ n)) ((R t).symm (along (turned f) (seen Φ) E z t)) := fun t => by
    have a := ((seen_sum hΦ (turned f t z)).const_smul (turn (-E * t))).mapL ((R t).symm.toContinuousLinearEquiv : W →L[ℂ] W)
    refine a.congr_fun fun n => ?_
    show _ = (R t).symm (turn (-E * t) • amp n (turned f t z) • Φ n)
    rw [smul_smul (turn (-E * t)), phase, map_smul, ← smul_smul]
  have force : HasSum (fun n => amp n z • (-Complex.I • turn ((energy f n - E) * t) • (R t).symm (acts A Φ n))) (-Complex.I • (R t).symm (push A (turned f t z) (along (turned f) (seen Φ) E z t) + turn (-E * t) • rest A Φ (turned f t z))) := by
    have a := (((acts_seen A hΦ (turned f t z)).const_smul (turn (-E * t))).mapL ((R t).symm.toContinuousLinearEquiv : W →L[ℂ] W)).const_smul (-Complex.I)
    have e : -Complex.I • ((R t).symm.toContinuousLinearEquiv : W →L[ℂ] W) (turn (-E * t) • (push A (turned f t z) (seen Φ (turned f t z)) + rest A Φ (turned f t z))) = -Complex.I • (R t).symm (push A (turned f t z) (along (turned f) (seen Φ) E z t) + turn (-E * t) • rest A Φ (turned f t z)) := by
      rw [along, map_smul (push A _), ← smul_add]
      rfl
    rw [← e]
    refine a.congr_fun fun n => ?_
    show _ = -Complex.I • (R t).symm (turn (-E * t) • amp n (turned f t z) • acts A Φ n)
    rw [smul_smul (turn (-E * t)), phase, map_smul, ← smul_smul, smul_comm (amp n z)]
  have d := slopes_add (acts_adds A hΦ z) (G := fun n t => amp n z • turn ((energy f n - E) * t) • (R t).symm (Φ n)) (G' := fun n t => amp n z • (-Complex.I • turn ((energy f n - E) * t) • (R t).symm (acts A Φ n)))
    (fun n s => (h n s).const_smul (amp n z)) (fun n s => by rw [norm_smul, norm_smul, norm_smul, norm_neg, Complex.norm_I, turn_norm, one_mul, one_mul, LinearIsometryEquiv.norm_map]) (fun s => (whole s).summable) t
  rw [force.tsum_eq] at d
  exact d.congr_of_eventuallyEq (Eventually.of_forall fun s => (whole s).tsum_eq.symm)

omit [DecidableEq κ] in
theorem push_sym (A : κ → W →L[ℂ] W) (z : κ → ℂ) : adjoint (push A z) = push A z := by
  simp only [push, map_sum, map_add, LinearIsometryEquiv.map_smulₛₗ, Complex.conj_conj, ContinuousLinearMap.adjoint_adjoint]
  exact Finset.sum_congr rfl fun k _ => add_comm _ _

/-- **Time out of a state without time.** Let `Φ` be any solution of the equation without time, with the length one. The strengths of single quanta have the sum of squares `g ^ 2`. If one asks for the amplitudes and phases of all waves, the matter obeys Schrödinger's equation in the classical light that is found. The phase of the light is the time. The rest in this equation has a mean square of at most `g ^ 2`, whatever the state is, however many waves there are, and however many quanta they have. -/
theorem light_course {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A : κ → W →L[ℂ] W} {E g : ℝ} {Φ : (κ →₀ ℕ) → W} (hΦ : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (h : Timeless f R A E Φ) (hg : ∑ k, ‖A k‖ ^ 2 ≤ g ^ 2) :
    Course (area κ) (turned f) R (push A) (seen Φ) (rest A Φ) E g where
  keeps := turned_keeps f
  start := turned_zero f
  goes := turned_add f
  sym := push_sym A
  inside := (seen_norm hΦ.summable).1
  whole := by rw [(seen_norm hΦ.summable).2, hΦ.tsum_eq]
  small := (rest_norm A hΦ.summable).1
  rest := (rest_le A hΦ.summable).trans (by rw [hΦ.tsum_eq, mul_one]; exact hg)
  moves := follows hΦ.summable h

#print axioms slopes_add
#print axioms turned_zero
#print axioms turned_add
#print axioms spin_keeps
#print axioms turned_keeps
#print axioms turned_square
#print axioms amp_turned
#print axioms products
#print axioms term_in
#print axioms term_out
#print axioms acts_size
#print axioms acts_adds
#print axioms follows
#print axioms push_sym
#print axioms light_course
end Lightclock
