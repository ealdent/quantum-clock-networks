import Inlight
import Counters
import Meddled
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- **An atom in light.** This is `Inlight` for the waves of a field. The matter is anything that exchanges quanta with finitely many waves. In a state of light and matter that never changes, the matter obeys Schrödinger's equation with a classical wave, and this wave goes on in time. In resonance all laws can be written down. There is an example with one wave and an atom with two levels. -/
namespace Atomlight
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight ContinuousLinearMap
open Counters (poor poor_norm)
open Histories hiding push
open Accord hiding only

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

section resonance
variable {U₀ : ℝ → V ≃ₗᵢ[ℂ] V}

/-- First `exp (- i t H)`, and then the law `U₀`. -/
noncomputable def after (U₀ : ℝ → V ≃ₗᵢ[ℂ] V) {H : V →L[ℂ] V} (hH : adjoint H = H) (t : ℝ) : V ≃ₗᵢ[ℂ] V := (Meddled.run (show IsSelfAdjoint H from hH) t).trans (U₀ t)

/-- **In resonance the law exists and can be written down.** If the law `U₀` carries the additional energy from the time `0` to the time `t`, then the law with this energy does first `exp (- i t K 0)` and then `U₀ t`. -/
theorem resonant {K : ℝ → V →L[ℂ] V} {H : V →L[ℂ] V} (hH : adjoint H = H) (sym : ∀ t, adjoint (K t) = K t) (carried : ∀ t x, K t (U₀ t x) = U₀ t (H x)) : Evolves U₀ (after U₀ hH) K where
  sym := sym
  start x := by
    show U₀ 0 (Meddled.run _ 0 x) = _
    rw [Meddled.run_eq, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply]
  moves x t := by
    have h0 : IsSelfAdjoint H := hH
    have e : (fun t => (U₀ t).symm (after U₀ hH t x)) = fun t => NormedSpace.exp ℝ (t • (-Complex.I) • H) x := funext fun t => by
      rw [← Meddled.run_eq h0]
      exact (U₀ t).symm_apply_apply _
    rw [e]
    have d := hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((-Complex.I) • H) t
    have d' := ((ContinuousLinearMap.apply ℂ V x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t d
    refine d'.congr_deriv ?_
    show ((-Complex.I) • H) (NormedSpace.exp ℝ (t • (-Complex.I) • H) x) = -Complex.I • (U₀ t).symm (K t (U₀ t (Meddled.run h0 t x)))
    rw [carried, LinearIsometryEquiv.symm_apply_apply, Meddled.run_eq h0]
    rfl

/-- A state with a sharp energy only turns. -/
theorem run_sharp {H : V →L[ℂ] V} (hH : IsSelfAdjoint H) {a : ℝ} {Φ : V} (sharp : H Φ = (a : ℂ) • Φ) (t : ℝ) : Meddled.run hH t Φ = turn (-a * t) • Φ := by
  set F : ℝ → V := fun t => turn (a * t) • NormedSpace.exp ℝ (t • (-Complex.I) • H) Φ with hF
  have d : ∀ t, HasDerivAt F 0 t := fun t => by
    have d1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) ((-Complex.I) • H) t
    have d2 := ((ContinuousLinearMap.apply ℂ V Φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t d1
    refine ((Anyroom.turn_moves a t).smul d2).congr_deriv ?_
    change turn (a * t) • NormedSpace.exp ℝ (t • (-Complex.I) • H) (((-Complex.I) • H) Φ) + (Complex.I * a * turn (a * t)) • NormedSpace.exp ℝ (t • (-Complex.I) • H) Φ = 0
    rw [ContinuousLinearMap.smul_apply, sharp, map_smul, map_smul, smul_smul, smul_smul, ← add_smul]
    have : turn (a * t) * (-Complex.I * a) + Complex.I * a * turn (a * t) = 0 := by ring
    rw [mul_assoc, this, zero_smul]
  have c := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  have c' : turn (a * t) • Meddled.run hH t Φ = Φ := by
    rw [Meddled.run_eq]
    refine c.trans ?_
    show turn (a * 0) • NormedSpace.exp ℝ ((0 : ℝ) • (-Complex.I) • H) Φ = Φ
    rw [zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply, mul_zero]
    simp [turn]
  nth_rw 2 [← c']
  rw [smul_smul, ← turn_add]
  have : a * t + -a * t = 0 := by ring
  rw [this]
  simp [turn]

theorem after_sharp {H : V →L[ℂ] V} (hH : adjoint H = H) {a : ℝ} {Φ : V} (sharp : H Φ = (a : ℂ) • Φ) (t : ℝ) : after U₀ hH t Φ = turn (-a * t) • U₀ t Φ := by
  show U₀ t (Meddled.run _ t Φ) = _
  rw [run_sharp _ sharp, map_smul]

/-- What leaves each part of an energy alone leaves the energy alone. -/
theorem carries {κ : Type*} {s : Finset κ} (Q : V ≃ₗᵢ[ℂ] V) (A : κ → V →L[ℂ] V) (h : ∀ k ∈ s, ∀ x, A k (Q x) = Q (A k x)) (x : V) : (∑ k ∈ s, (A k + adjoint (A k))) (Q x) = Q ((∑ k ∈ s, (A k + adjoint (A k))) x) := by
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := turned_star (R := Q) (A := A k) (c := 1) norm_one (fun x => by rw [one_smul]; exact h k hk x) x
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, map_add, h k hk, this, map_one, one_smul]

end resonance

section light
open Stored Waveclocks Overtones Travels Anyroom MeasureTheory
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R m : ℝ → W ≃ₗᵢ[ℂ] W}

omit [CompleteSpace W] in
theorem law_at (t : ℝ) (x : Field κ W) (n : κ →₀ ℕ) : law f R t x n = turn (-energy f n * t) • R t (x n) := swing_at _ _ _ x n

omit [CompleteSpace W] in
theorem law_back (t : ℝ) (x : Field κ W) (n : κ →₀ ℕ) : (law f R t).symm x n = conj (turn (-energy f n * t)) • (R t).symm (x n) := by
  have h : law f R t ((law f R t).symm x) n = x n := by rw [LinearIsometryEquiv.apply_symm_apply]
  have tt : conj (turn (-energy f n * t)) * turn (-energy f n * t) = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, turn_norm]; simp
  rw [← h, law_at, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul, tt, one_smul]

/-- **A law of the matter is a law of the matter with the waves beside it.** If the matter alone follows a law with the additional energy `K t`, then matter and waves together, without any force from the matter on the waves, follow the law with the same additional energy. The energies `K t` have a common bound. -/
theorem carry {K : ℝ → W →L[ℂ] W} (h : Evolves R m K) {C : ℝ} (bound : ∀ t, ‖K t‖ ≤ C) (sym : ∀ t, adjoint (beside (κ := κ) (K t)) = beside (K t)) : Evolves (law (κ := κ) f R) (law f m) fun t => beside (K t) where
  sym := sym
  start x := same fun n => by rw [law_at, law_at, h.start]
  moves x t := by
    set F : ℝ → Field κ W := fun t => (law f R t).symm (law f m t x) with hF
    set D : Field κ W := -Complex.I • (law f R t).symm (beside (K t) (law f m t x)) with hD
    have tt : ∀ (t : ℝ) (n : κ →₀ ℕ), conj (turn (-energy f n * t)) * turn (-energy f n * t) = 1 := fun t n => by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, turn_norm]; simp
    have Fn : ∀ t n, F t n = (R t).symm (m t (x n)) := fun t n => by
      rw [hF]
      show (law f R t).symm (law f m t x) n = _
      rw [law_back, law_at, map_smul, smul_smul, tt, one_smul]
    have Dn : ∀ n, D n = -Complex.I • (R t).symm (K t (m t (x n))) := fun n => by
      rw [hD, at_smul, law_back, beside_at, law_at, map_smul, map_smul, smul_smul, smul_smul, mul_assoc, tt, mul_one]
    have d : ∀ n s, HasDerivAt (fun t => (R t).symm (m t (x n))) (-Complex.I • (R s).symm (K s (m s (x n)))) s := fun n s => h.moves (x n) s
    have C0 : 0 ≤ C := (norm_nonneg _).trans (bound 0)
    have dle : ∀ n s, ‖-Complex.I • (R s).symm (K s (m s (x n)))‖ ≤ C * ‖x n‖ := fun n s => by
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map]
      refine ((K s).le_opNorm _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (bound s) (norm_nonneg _)
    have sub_at : ∀ (a b : Field κ W) n, (a - b) n = a n - b n := fun a b n => Measure.ae_count_iff.mp (Lp.coeFn_sub a b) n
    have entry : ∀ s n, (F s - F t - (s - t) • D) n = (R s).symm (m s (x n)) - (R t).symm (m t (x n)) - (s - t) • (-Complex.I • (R t).symm (K t (m t (x n)))) := fun s n => by
      have : ((s - t) • D : Field κ W) = ((s - t : ℝ) : ℂ) • D := (Complex.coe_smul _ _).symm
      rw [sub_at, sub_at, this, at_smul, Fn, Fn, Dn, Complex.coe_smul]
    have small : ∀ s n, ‖s - t‖⁻¹ * ‖(F s - F t - (s - t) • D) n‖ ≤ 2 * C * ‖x n‖ := fun s n => by
      have a := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (fun u _ => (d n u).hasDerivWithinAt) (fun u _ => dle n u) (Set.mem_univ t) (Set.mem_univ s)
      have b := dle n t
      by_cases z : ‖s - t‖ = 0
      · rw [z, inv_zero, zero_mul]; positivity
      · have pos : 0 < ‖s - t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)
        rw [inv_mul_le_iff₀ pos, entry]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul]
        have := mul_le_mul_of_nonneg_left b pos.le
        linarith
    have sq : ∀ s, (‖s - t‖⁻¹ * ‖F s - F t - (s - t) • D‖) ^ 2 = ∫ n, (‖s - t‖⁻¹ * ‖(F s - F t - (s - t) • D) n‖) ^ 2 ∂(Measure.count : Measure (κ →₀ ℕ)) := fun s => by
      rw [mul_pow, ← chance_all, chance, Measure.restrict_univ, ← integral_const_mul]
      simp only [mul_pow]
    have lim : Filter.Tendsto (fun s => ∫ n, (‖s - t‖⁻¹ * ‖(F s - F t - (s - t) • D) n‖) ^ 2 ∂(Measure.count : Measure (κ →₀ ℕ))) (nhds t) (nhds (∫ _, (0 : ℝ) ∂(Measure.count : Measure (κ →₀ ℕ)))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun n => (2 * C) ^ 2 * ‖x n‖ ^ 2) (Filter.Eventually.of_forall fun s => StronglyMeasurable.of_discrete.aestronglyMeasurable) (Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall fun n => ?_) ((Lp.memLp x).norm.integrable_sq.const_mul _) (Filter.Eventually.of_forall fun n => ?_)
      · show _ ≤ (2 * C) ^ 2 * ‖x n‖ ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (small s n) 2
      · have := (hasDerivAt_iff_tendsto.mp (d n t)).pow 2
        rw [zero_pow two_ne_zero] at this
        refine this.congr fun s => ?_
        rw [entry]
    rw [integral_zero] at lim
    rw [hasDerivAt_iff_tendsto]
    have r := (lim.congr fun s => (sq s).symm).sqrt
    rw [Real.sqrt_zero] at r
    exact r.congr fun s => Real.sqrt_sq (by positivity)

omit [Countable κ] [CompleteSpace W] in
theorem beside_only (B : W →L[ℂ] W) (n : κ →₀ ℕ) (w : W) : beside (κ := κ) B (only n w) = only n (B w) := by
  classical
  refine same fun k => ?_
  rw [beside_at, only_at, only_at]
  split <;> simp

omit [Countable κ] in
theorem beside_star (B : W →L[ℂ] W) : adjoint (beside (κ := κ) B) = beside (adjoint B) := by
  refine ContinuousLinearMap.ext fun x => same fun n => ext_inner_left ℂ fun w => ?_
  rw [beside_at, adjoint_inner_right, ← only_inner, adjoint_inner_right, beside_only, only_inner]

omit [Countable κ] [CompleteSpace W] in
theorem beside_smul (c : ℂ) (B : W →L[ℂ] W) : beside (κ := κ) (c • B) = c • beside B :=
  ContinuousLinearMap.ext fun x => same fun n => by
    show _ = (c • beside (κ := κ) B x) n
    rw [beside_at, at_smul, beside_at]; rfl

omit [Countable κ] [CompleteSpace W] in
theorem beside_add (A B : W →L[ℂ] W) : beside (κ := κ) (A + B) = beside A + beside B :=
  ContinuousLinearMap.ext fun x => same fun n => by
    show _ = (beside (κ := κ) A x + beside (κ := κ) B x) n
    rw [beside_at, at_add, beside_at, beside_at]; rfl

omit [Countable κ] [CompleteSpace W] in
theorem beside_sum {ι : Type*} (s : Finset ι) (B : ι → W →L[ℂ] W) : beside (κ := κ) (∑ i ∈ s, B i) = ∑ i ∈ s, beside (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact ContinuousLinearMap.ext fun x => same fun n => by rw [beside_at]; exact (Measure.ae_count_iff.mp (Lp.coeFn_zero W 2 (Measure.count : Measure (κ →₀ ℕ))) n).symm
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, beside_add, ih]

omit [Countable κ] [CompleteSpace W] in
theorem beside_norm (B : W →L[ℂ] W) : ‖beside (κ := κ) B‖ ≤ ‖B‖ := ContinuousLinearMap.norm_compLpL_le _

omit [Countable κ] in
/-- A force on the matter is the same force with the waves beside it. -/
theorem beside_drive (g : κ → W →L[ℂ] W) (ω : κ → ℝ) (s : Finset κ) (w : κ → ℂ) (t : ℝ) : beside (κ := κ) (drive g ω s w t) = drive (fun k => beside (g k)) ω s w t := by
  rw [drive, drive, beside_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [beside_add, ← beside_star, beside_smul]

omit [Countable κ] in
/-- The size of the force. -/
theorem drive_norm (g : κ → W →L[ℂ] W) (ω : κ → ℝ) (s : Finset κ) {w : κ → ℂ} (w1 : ∀ k, ‖w k‖ = 1) (t : ℝ) : ‖drive g ω s w t‖ ≤ ∑ k ∈ s, 2 * ‖g k‖ :=
  norm_sum_le_of_le _ fun k _ => (norm_add_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map, norm_smul, norm_mul, w1, turn_norm]; ring)

/-- **Light and matter.** The matter is anything, with any law `R` of its own. With the wave `k` it exchanges quanta: it takes up a quantum and does `g k`, or it gives a quantum and does the reverse. -/
theorem coupled {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (s : Finset κ) (hU : Evolves (law f R) U fun _ => push hand (fun k => beside (g k)) s) : Coupled (law f R) U hand (fun k => beside (g k)) (fun k => -f k) s where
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
  whole := hU

/-- **Matter in light obeys Schrödinger's equation with a classical wave.** The waves are any finite set `s` of waves of a field, with any frequencies `f k`. The law of light and matter together is `U`. The energy between them does not depend on time, and the state `Φ` never changes. For each wave of `s` the chance that it is empty is at most `ε ^ 2`. Then for each length of time `T` and each small number `x` the state is a mixture of finitely many histories `χ j`. In the history `j` the wave `k` goes on with its own frequency from the position `w j k`. The matter follows the law `m j`, which depends on time: this is the law of the matter alone with the force of the classical wave with the positions `w j`. -/
theorem in_light [DecidableEq κ] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (s : Finset κ) (hU : Evolves (law f R) U fun _ => push hand (fun k => beside (g k)) s) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) {ε T : ℝ} (e0 : 0 ≤ ε) (T0 : 0 ≤ T) (seldom : ∀ k ∈ s, 1 - ε ^ 2 ≤ ‖hand k Φ‖ ^ 2) {x : ℝ} (x0 : 0 < x) {G y : ℝ} (hG : G = ∑ k ∈ s, ‖g k‖) (hy : y = x + 2 * (T * (G * ε))) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ B : Field κ W →L[ℂ] Field κ W, (∀ k ∈ s, B * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * B) → ‖∑ j, ⟪U t (χ j), B (U t (χ j))⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ 2 * (T * (G * ε)) * ‖B‖) ∧
      ∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive g (fun k => -f k) s (w j))) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ (t * (2 * G * y)) ^ 2 := by
  have G0 : ∑ k ∈ s, ‖beside (κ := κ) (g k)‖ ≤ G := by rw [hG]; exact Finset.sum_le_sum fun k _ => beside_norm _
  have G00 : 0 ≤ ∑ k ∈ s, ‖beside (κ := κ) (g k)‖ := Finset.sum_nonneg fun k _ => norm_nonneg (beside (κ := κ) (g k))
  set y' := x + 2 * (T * ((∑ k ∈ s, ‖beside (κ := κ) (g k)‖) * ε)) with hy'
  have y0 : 0 ≤ y' := by positivity
  have Gε : 2 * (T * ((∑ k ∈ s, ‖beside (κ := κ) (g k)‖) * ε)) ≤ 2 * (T * (G * ε)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right G0 e0) T0) zero_le_two
  have yy : y' ≤ y := by rw [hy]; exact add_le_add_left Gε _
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := (coupled g s hU).matter one rest e0 T0 (fun k hk => by
    refine le_of_sq_le_sq ?_ e0
    have := poor_norm (Finsupp.single k 1) Φ
    rw [← hand_take, one] at this
    have p : poor (Finsupp.single k 1) Φ = Φ - adjoint (hand k) (hand k Φ) := by rw [hand_take]; rfl
    rw [← p, this]
    linarith [seldom k hk]) x0 rfl hy'
  refine ⟨J, i, χ, w, w1, sum, fun t t0 tT => ?_⟩
  obtain ⟨a, b, c⟩ := all t t0 tT
  refine ⟨fun k hk => (a k hk).trans (pow_le_pow_left₀ y0 yy 2), fun B hB => (b B hB).trans (mul_le_mul_of_nonneg_right Gε (norm_nonneg _)), fun m hm => ?_⟩
  refine (c (fun j => law f (m j)) fun j => ?_).trans (pow_le_pow_left₀ (mul_nonneg t0 (mul_nonneg (mul_nonneg zero_le_two G00) y0)) (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left G0 zero_le_two) yy y0 (mul_nonneg zero_le_two (G00.trans G0))) t0) 2)
  have := carry (f := f) (hm j) (fun t => drive_norm g _ s (w1 j) t) fun t => by rw [beside_star, (hm j).sym]
  simpa only [beside_drive] using this

/-- **If the waves are never empty, the error is as small as one likes.** Then the mixture shows exactly what `Φ` shows, at every time, for everything that leaves the reversed hands alone. -/
theorem sure [DecidableEq κ] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (s : Finset κ) (hU : Evolves (law f R) U fun _ => push hand (fun k => beside (g k)) s) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (never : ∀ k ∈ s, ‖hand k Φ‖ = 1) {T : ℝ} (T0 : 0 ≤ T) {δ : ℝ} (d0 : 0 < δ) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ δ ^ 2) ∧
      (∀ B : Field κ W →L[ℂ] Field κ W, (∀ k ∈ s, B * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * B) → ∑ j, ⟪U t (χ j), B (U t (χ j))⟫_ℂ = ⟪Φ, B Φ⟫_ℂ) ∧
      ∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive g (fun k => -f k) s (w j))) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ δ ^ 2 := by
  have G0 : 0 ≤ ∑ k ∈ s, ‖g k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set c := 1 + T * (2 * ∑ k ∈ s, ‖g k‖) with hc
  have c1 : 1 ≤ c := by rw [hc]; linarith [mul_nonneg T0 (mul_nonneg zero_le_two G0)]
  have c0 : 0 < c := by linarith
  have x0 : 0 < δ / c := div_pos d0 c0
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := in_light g s hU one rest le_rfl T0 (fun k hk => by rw [never k hk]; norm_num) x0 rfl rfl
  have z : 2 * (T * ((∑ k ∈ s, ‖g k‖) * 0)) = 0 := by ring
  rw [z] at all
  refine ⟨J, i, χ, w, w1, sum, fun t t0 tT => ?_⟩
  obtain ⟨p1, p2, p3⟩ := all t t0 tT
  rw [add_zero] at p1 p3
  refine ⟨fun k hk => (p1 k hk).trans (pow_le_pow_left₀ x0.le (div_le_self d0.le c1) 2), fun B hB => ?_, fun m hm => (p3 m hm).trans (pow_le_pow_left₀ (mul_nonneg t0 (mul_nonneg (mul_nonneg zero_le_two G0) x0.le)) ?_ 2)⟩
  · have := p2 B hB
    rw [zero_mul] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  · calc t * (2 * (∑ k ∈ s, ‖g k‖) * (δ / c)) = t * (2 * ∑ k ∈ s, ‖g k‖) * (δ / c) := by ring
      _ ≤ c * (δ / c) := mul_le_mul_of_nonneg_right (by rw [hc]; linarith [mul_le_mul_of_nonneg_right tT (mul_nonneg zero_le_two G0)]) x0.le
      _ = δ := mul_div_cancel₀ _ c0.ne'

/-- **Resonance.** Let the matter take up exactly the energy of a quantum with every step `g k`. Then the energy of the interaction is carried by the law without it. -/
theorem push_carried (g : κ → W →L[ℂ] W) (s : Finset κ) (takes : ∀ k ∈ s, ∀ t x, g k (R t x) = turn (f k * t) • R t (g k x)) (t : ℝ) (x : Field κ W) : push hand (fun k => beside (g k)) s (law f R t x) = law f R t (push hand (fun k => beside (g k)) s x) := by
  refine carries (law f R t) (fun k => beside (g k) * hand k) (fun k hk x => ?_) x
  have a := (waves f R).ticks k t (Set.mem_univ t) x
  rw [zero_mul] at a
  have a' := sub_eq_zero.mp (norm_le_zero_iff.mp a)
  rw [ContinuousLinearMap.mul_apply, a', map_smul]
  refine same fun n => ?_
  rw [at_smul, beside_at, law_at, law_at, map_smul, takes k hk, ContinuousLinearMap.mul_apply, beside_at, smul_smul, smul_smul, ← turn_add, ← turn_add]
  congr 2
  ring

omit [Countable κ] in
/-- In resonance the force of a classical wave is carried by the law of the matter. -/
theorem drive_carried (g : κ → W →L[ℂ] W) (s : Finset κ) (takes : ∀ k ∈ s, ∀ t x, g k (R t x) = turn (f k * t) • R t (g k x)) (w : κ → ℂ) (t : ℝ) (x : W) : drive g (fun k => -f k) s w t (R t x) = R t (drive g (fun k => -f k) s w 0 x) := by
  have c : ∀ k ∈ s, ∀ x, (w k • g k) (R t x) = turn (f k * t) • R t ((w k • g k) x) := fun k hk x => by
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, takes k hk, map_smul, smul_comm]
  rw [drive, drive, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have z : (w k * turn (-f k * 0)) • g k = w k • g k := by rw [mul_zero]; simp [turn]
  have o : turn (-f k * t) * turn (f k * t) = 1 := by
    rw [← turn_add]
    have : f k * t + -f k * t = 0 := by ring
    rw [this]
    simp [turn]
  have m : (w k * turn (-f k * t)) • g k = turn (-f k * t) • (w k • g k) := by rw [mul_comm, mul_smul]
  have st : adjoint (turn (-f k * t) • (w k • g k)) = conj (turn (-f k * t)) • adjoint (w k • g k) := star_smul _ _
  have e' := turned_star (R := R t) (turn_norm (f k * t)) (c k hk) x
  rw [z, m, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, map_add, st, ContinuousLinearMap.smul_apply (turn (-f k * t)), ContinuousLinearMap.smul_apply (conj (turn (-f k * t))), c k hk, e', smul_smul, smul_smul, ← map_mul, o, map_one, one_smul, one_smul]

/-- **In resonance the law of light and matter together exists.** -/
theorem law_whole (g : κ → W →L[ℂ] W) (s : Finset κ) (takes : ∀ k ∈ s, ∀ t x, g k (R t x) = turn (f k * t) • R t (g k x)) :
    Evolves (law f R) (after (law f R) (push_sym hand (fun k => beside (κ := κ) (g k)) s)) (fun _ => push hand (fun k => beside (g k)) s) :=
  resonant _ (fun _ => push_sym _ _ _) (push_carried g s takes)

omit [Countable κ] in
/-- **In resonance the law of the matter exists in every classical wave.** -/
theorem law_matter (g : κ → W →L[ℂ] W) (s : Finset κ) (takes : ∀ k ∈ s, ∀ t x, g k (R t x) = turn (f k * t) • R t (g k x)) (w : κ → ℂ) : Evolves R (after R (drive_sym g (fun k => -f k) s w 0)) (drive g (fun k => -f k) s w) :=
  resonant _ (drive_sym g _ s w) (drive_carried g s takes w)

section example_
variable {up low : W} {g : W →L[ℂ] W} {k : κ} {a e : ℝ}

theorem put_only (q n : κ →₀ ℕ) (w : W) : adjoint (take (W := W) q) (only n w) = only (n + q) w := by
  classical
  refine same fun m => ?_
  rw [only_at]
  by_cases h : ∃ l, l + q = m
  · obtain ⟨l, rfl⟩ := h
    have r : adjoint (take q) (only n w) (l + q) = only n w l := raise_at _ (only n w) l
    rw [r, only_at]
    simp
  · push_neg at h
    have r : adjoint (take q) (only n w) m = 0 := raise_none _ (only n w) h
    rw [r, if_neg fun c => h n c.symm]

omit [CompleteSpace W] in
theorem law_only (t : ℝ) (n : κ →₀ ℕ) (w : W) : law f R t (only n w) = turn (-energy f n * t) • only n (R t w) := by
  classical
  refine same fun m => ?_
  rw [law_at, at_smul, only_at, only_at]
  split
  · next h => rw [h]
  · rw [map_zero, smul_zero, smul_zero]

omit [Countable κ] [CompleteSpace W] in
theorem only_smul (n : κ →₀ ℕ) (c : ℂ) (w : W) : only n (c • w) = c • only n w := by
  classical
  refine same fun m => ?_
  rw [at_smul, only_at, only_at]
  split
  · rfl
  · rw [smul_zero]

/-- **The atom and the wave share one quantum.** Either the atom is up and there are `n` quanta, or it is down and there is one more quantum in the wave. Both have the same chance. -/
noncomputable def shared (up low : W) (k : κ) (n : κ →₀ ℕ) : Field κ W := ((√2 : ℝ) : ℂ)⁻¹ • (only n up + only (n + Finsupp.single k 1) low)

omit [Countable κ] in
theorem shared_one (hu : ‖up‖ = 1) (hl : ‖low‖ = 1) (n : κ →₀ ℕ) : ‖shared up low k n‖ = 1 := by
  classical
  have ne : n ≠ n + Finsupp.single k 1 := fun h => by simpa using DFunLike.congr_fun h k
  have o : ∀ (m : κ →₀ ℕ) (w : W), ‖only m w‖ ^ 2 = ‖w‖ ^ 2 := fun m w => by
    have : ⟪only m w, only m w⟫_ℂ = ⟪w, w⟫_ℂ := by rw [only_inner, only_at, if_pos rfl]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    exact_mod_cast this
  have c : ⟪only n up, only (n + Finsupp.single k 1) low⟫_ℂ = 0 := by rw [only_inner, only_at, if_neg ne, inner_zero_right]
  have s : ‖only n up + only (n + Finsupp.single k 1) low‖ ^ 2 = 2 := by
    rw [@norm_add_sq ℂ, c, o, o, hu, hl]
    norm_num
  have s' : ‖only n up + only (n + Finsupp.single k 1) low‖ = √2 := by rw [← s, Real.sqrt_sq (norm_nonneg _)]
  rw [shared, norm_smul, s', norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel₀ (by positivity)]

omit [CompleteSpace W] in
theorem take_shared (q n : κ →₀ ℕ) : take q (shared up low k (n + q)) = shared up low k n := by
  have h : ∀ (m : κ →₀ ℕ) (w : W), take q (only (m + q) w) = only m w := fun m w => lower_only (σ := (· + q)) (hσ := add_left_injective q) m w
  rw [shared, map_smul, map_add, h, add_right_comm, h, shared]

omit [Countable κ] in
theorem push_single {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (b v v' : V →L[ℂ] V) (hv : adjoint v = v') (k : κ) (x : V) : Inlight.push (fun _ => b) (fun _ => v) {k} x = v (b x) + adjoint b (v' x) := by
  rw [Inlight.push, Finset.sum_singleton, Inlight.star_mul', hv]
  rfl

/-- What the interaction with one wave does. -/
theorem push_one (g : W →L[ℂ] W) (k : κ) (x : Field κ W) : Inlight.push hand (fun _ => beside g) {k} x = beside g (hand k x) + adjoint (hand k) (beside (adjoint g) x) := by
  have h := push_single (V := Field κ W) (hand (W := W) k) (beside (κ := κ) g) (beside (κ := κ) (adjoint g)) (beside_star (κ := κ) g) k x
  rw [← h, Inlight.push, Inlight.push, Finset.sum_singleton, Finset.sum_singleton]

/-- The atom has two levels. The step `g` leads from `low` to `up` with the strength `a`, and its reverse leads back. The energy of the interaction is sharp in the state `shared`. -/
theorem shared_sharp (g1 : g low = (a : ℂ) • up) (g2 : g up = 0) (g3 : adjoint g up = (a : ℂ) • low) (g4 : adjoint g low = 0) (n : κ →₀ ℕ) :
    push hand (fun _ => beside g) {k} (shared up low k (n + Finsupp.single k 1)) = (a : ℂ) • shared up low k (n + Finsupp.single k 1) := by
  have h : ∀ (m : κ →₀ ℕ) (w : W), hand k (only (m + Finsupp.single k 1) w) = only m w := fun m w => by rw [hand_take]; exact lower_only (σ := (· + Finsupp.single k 1)) (hσ := add_left_injective _) m w
  have z : ∀ m : κ →₀ ℕ, only m (0 : W) = 0 := fun m => by
    have := only_smul m (0 : ℂ) (0 : W)
    rwa [zero_smul, zero_smul] at this
  set m := n + Finsupp.single k 1
  have one : push hand (fun _ => beside g) {k} (only m up) = (a : ℂ) • only (m + Finsupp.single k 1) low := by
    rw [push_one, h n up, beside_only, beside_only, g2, g3, z, zero_add, hand_take, put_only, only_smul]
  have two : push hand (fun _ => beside g) {k} (only (m + Finsupp.single k 1) low) = (a : ℂ) • only m up := by
    rw [push_one, h m low, beside_only, beside_only, g1, g4, z, map_zero, add_zero, only_smul]
  rw [shared, map_smul, map_add, one, two, ← smul_add, smul_comm, add_comm (only (m + Finsupp.single k 1) low)]

/-- **An atom with two levels in a wave.** The atom has the levels `low` and `up`. Their distance is the energy `f k` of a quantum. In the state `shared` nothing ever changes, although atom and wave act on each other. -/
theorem shared_rests (g1 : g low = (a : ℂ) • up) (g2 : g up = 0) (g3 : adjoint g up = (a : ℂ) • low) (g4 : adjoint g low = 0) (r1 : ∀ t, R t up = turn (-(e + f k) * t) • up) (r2 : ∀ t, R t low = turn (-e * t) • low) (n : κ →₀ ℕ) (t : ℝ) :
    after (law f R) (push_sym hand (fun _ => beside (κ := κ) g) {k}) t (shared up low k (n + Finsupp.single k 1)) = turn (-(a + energy f (n + Finsupp.single k 1) + e + f k) * t) • shared up low k (n + Finsupp.single k 1) := by
  rw [after_sharp _ (shared_sharp g1 g2 g3 g4 n)]
  set m := n + Finsupp.single k 1
  have l : law f R t (shared up low k m) = turn (-(energy f m + e + f k) * t) • shared up low k m := by
    have e1 : -(e + f k) * t + -energy f m * t = -(energy f m + e + f k) * t := by ring
    have e2 : -e * t + -energy f (m + Finsupp.single k 1) * t = -(energy f m + e + f k) * t := by rw [energy_add, energy_one, Nat.cast_one]; ring
    rw [shared, map_smul, map_add, law_only, law_only, r1, r2, only_smul, only_smul, smul_smul, smul_smul, ← turn_add, ← turn_add, e1, e2, ← smul_add, smul_comm]
  rw [l, smul_smul, ← turn_add]
  congr 2
  ring

/-- **An atom and one wave, with an error as small as one likes.** The atom has two levels and acts on the wave, and the law `U` of both is written down. The state `shared` of atom and wave never changes. There are `n` quanta in the wave and one that is shared. For every stretch of time `T` and every error `δ` this state is a mixture of finitely many histories `χ j`. In each of them the wave goes on. The atom follows Schrödinger's equation with a force that turns with the frequency of the wave, up to `δ` in the mean square over the histories, at every time up to `T`. This law of the atom is `after R _`. One quantum in the wave is enough. -/
theorem atom [DecidableEq κ] (hu : ‖up‖ = 1) (hl : ‖low‖ = 1) (g1 : g low = (a : ℂ) • up) (g2 : g up = 0) (g3 : adjoint g up = (a : ℂ) • low) (g4 : adjoint g low = 0) (r1 : ∀ t, R t up = turn (-(e + f k) * t) • up) (r2 : ∀ t, R t low = turn (-e * t) • low) (takes : ∀ t x, g (R t x) = turn (f k * t) • R t (g x))
    {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (hU : U = after (law f R) (push_sym hand (fun _ => beside (κ := κ) g) {k})) (n : κ →₀ ℕ) {Φ : Field κ W} (hΦ : Φ = shared up low k (n + Finsupp.single k 1)) {T : ℝ} (T0 : 0 ≤ T) {δ : ℝ} (d0 : 0 < δ) :
    ‖Φ‖ = 1 ∧ (∀ t, ∃ p : ℂ, U t Φ = p • Φ) ∧
      ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
        ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ δ ^ 2 ∧
        (∀ B : Field κ W →L[ℂ] Field κ W, B * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * B → ∑ j, ⟪U t (χ j), B (U t (χ j))⟫_ℂ = ⟪Φ, B Φ⟫_ℂ) ∧
        ∑ j, ‖U t (χ j) - law f (after R (drive_sym (fun _ => g) (fun k => -f k) {k} (w j) 0)) t (χ j)‖ ^ 2 ≤ δ ^ 2 := by
  have norm1 : ‖Φ‖ = 1 := by rw [hΦ]; exact shared_one hu hl _
  have never : ‖hand k Φ‖ = 1 := by rw [hΦ, hand_take, take_shared, shared_one hu hl]
  have tk : ∀ j ∈ ({k} : Finset κ), ∀ t x, g (R t x) = turn (f j * t) • R t (g x) := fun j hj => by rw [Finset.mem_singleton.mp hj]; exact takes
  have p : ∀ t, ∃ p : ℂ, U t Φ = p • Φ := fun t => ⟨_, by rw [hU, hΦ]; exact shared_rests g1 g2 g3 g4 r1 r2 n t⟩
  have whole : Evolves (law f R) U fun _ => push hand (fun _ => beside g) {k} := by rw [hU]; exact law_whole (fun _ => g) {k} tk
  clear hU hΦ
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := sure (fun _ => g) {k} whole norm1 p (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact never) T0 d0
  refine ⟨norm1, p, J, i, χ, w, w1, sum, fun t t0 tT => ?_⟩
  obtain ⟨p1, p2, p3⟩ := all t t0 tT
  exact ⟨p1 k (Finset.mem_singleton_self k), fun B hB => p2 B fun j hj => by rw [Finset.mem_singleton.mp hj]; exact hB, p3 _ fun j => law_matter (fun _ => g) {k} tk (w j)⟩

end example_

end light

#print axioms resonant
#print axioms run_sharp
#print axioms after_sharp
#print axioms carries
#print axioms law_at
#print axioms law_back
#print axioms carry
#print axioms beside_only
#print axioms beside_star
#print axioms beside_smul
#print axioms beside_add
#print axioms beside_sum
#print axioms beside_norm
#print axioms beside_drive
#print axioms drive_norm
#print axioms coupled
#print axioms in_light
#print axioms sure
#print axioms push_carried
#print axioms drive_carried
#print axioms law_whole
#print axioms law_matter
#print axioms put_only
#print axioms law_only
#print axioms only_smul
#print axioms shared_one
#print axioms take_shared
#print axioms push_single
#print axioms push_one
#print axioms shared_sharp
#print axioms shared_rests
#print axioms atom
end Atomlight
