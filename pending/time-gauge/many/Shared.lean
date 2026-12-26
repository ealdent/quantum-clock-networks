import Settle
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/- Two coupled equations of first order, X' = θ'P and P' = -θ'X - bHX - R.
   If b falls fast enough, each of the two turning parts of the solution follows
   Schrödinger's equation with the energy H and one time τ, up to an error that
   dies out. -/
namespace Shared
open Filter Topology Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- What Schrödinger's equation with the energy H does in the time t. -/
noncomputable def turn (H : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E := NormedSpace.exp ℂ ((t : ℂ) • ((-I) • H))

theorem turn_zero (H : E →L[ℂ] E) : turn H 0 = 1 := by simp [turn, NormedSpace.exp_zero]

variable [CompleteSpace E]

theorem turn_add (H : E →L[ℂ] E) (s t : ℝ) : turn H (s + t) = turn H s * turn H t := by
  have c : Commute ((s : ℂ) • ((-I) • H)) ((t : ℂ) • ((-I) • H)) := ((Commute.refl _).smul_left _).smul_right _
  rw [turn, turn, turn, ← NormedSpace.exp_add_of_commute c, ofReal_add, add_smul]

theorem turn_back (H : E →L[ℂ] E) (t : ℝ) (x : E) : turn H t (turn H (-t) x) = x := by
  rw [← ContinuousLinearMap.mul_apply, ← turn_add, add_neg_cancel, turn_zero]; rfl

omit [CompleteSpace E] in
/-- A product of an operator and a state that both change. -/
theorem applied {U : ℝ → E →L[ℂ] E} {U' : E →L[ℂ] E} {y : ℝ → E} {y' : E} {s : ℝ} (hU : HasDerivAt U U' s) (hy : HasDerivAt y y' s) :
    HasDerivAt (fun s => U s (y s)) (U' (y s) + U s y') s :=
  ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hU).clm_apply hy

theorem turns (H : E →L[ℂ] E) {τ : ℝ → ℝ} {τ' s : ℝ} (hτ : HasDerivAt τ τ' s) :
    HasDerivAt (fun s => turn H (τ s)) ((τ' : ℂ) • (turn H (τ s) * ((-I) • H))) s :=
  HasDerivAt.scomp (h := fun s => ((τ s : ℝ) : ℂ)) (g₁ := fun z : ℂ => NormedSpace.exp ℂ (z • ((-I) • H))) s
    (hasDerivAt_exp_smul_const ((-I) • H) _) hτ.ofReal_comp

/-- A state y that changes moves, seen from the turning frame, by what is left of
    its change after Schrödinger's equation is taken out. -/
theorem seen (H : E →L[ℂ] E) {y : ℝ → E} {y' : E} {τ : ℝ → ℝ} {τ' s : ℝ} (hy : HasDerivAt y y' s) (hτ : HasDerivAt τ τ' s) :
    HasDerivAt (fun s => turn H (τ s) (y s)) (turn H (τ s) (y' - (I * τ') • H (y s))) s := by
  convert applied (turns H hτ) hy using 1
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, map_sub, map_smul]
  module

/-- **Schrödinger's equation** for the energy H. -/
theorem schroedinger (H : E →L[ℂ] E) (x : E) (t : ℝ) : HasDerivAt (fun t => turn H t x) (-(I • H (turn H t x))) t := by
  have h : HasDerivAt (fun t : ℝ => turn H t) (((1 : ℝ) : ℂ) • (((-I) • H) * turn H t)) t :=
    HasDerivAt.scomp (h := fun t : ℝ => (t : ℂ)) (g₁ := fun z : ℂ => NormedSpace.exp ℂ (z • ((-I) • H))) t
      (hasDerivAt_exp_smul_const' ((-I) • H) _) (hasDerivAt_id t).ofReal_comp
  convert applied h (hasDerivAt_const t x) using 1
  simp

/-- It keeps the size of the state. -/
theorem norm_turn {H : E →L[ℂ] E} (sa : (H : E →ₗ[ℂ] E).IsSymmetric) (t : ℝ) (x : E) : ‖turn H t x‖ = ‖x‖ := by
  have d : ∀ t, HasDerivAt (fun t => inner ℂ (turn H t x) (turn H t x)) 0 t := fun t => by
    convert (schroedinger H x t).inner ℂ (schroedinger H x t) using 1
    have r : inner ℂ (H (turn H t x)) (turn H t x) = inner ℂ (turn H t x) (H (turn H t x)) := sa _ _
    rw [inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left, r, conj_I]
    ring
  have c := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) fun t => (d t).deriv
  have := c t 0
  rw [turn_zero, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast this)

/-- The part of the solution that turns with the sign ε, written so that the
    common phase θ is taken out. For ε = 1 the universe grows. -/
noncomputable def part (ε : ℝ) (θ : ℝ → ℝ) (X P : ℝ → E) (s : ℝ) : E :=
  exp (I * ε * θ s) • ((1 / 2 : ℂ) • (X s + (I * ε) • P s))

/-- The same with a small correction. -/
noncomputable def near (H : E →L[ℂ] E) (ε : ℝ) (θ b : ℝ → ℝ) (X P : ℝ → E) (s : ℝ) : E :=
  exp (I * ε * θ s) • ((1 / 2 : ℂ) • (X s + (I * ε) • P s) + ((b s ^ 2 / 8 : ℝ) : ℂ) • H (X s - (I * ε) • P s))

/-- What is left of the change of the corrected part. -/
noncomputable def rest (H : E →L[ℂ] E) (ε b b' : ℝ) (x p r : E) : E :=
  (-(I * ε / 2)) • r + ((b * b' / 4 : ℝ) : ℂ) • H (x - (I * ε) • p) + (I * ε * b ^ 3 / 8) • H (H (x + (1 / 2 : ℂ) • (x - (I * ε) • p))) + (I * ε * b ^ 2 / 8) • H r

theorem unit {ε : ℝ} (h : ε * ε = 1) : (I * ε) * (I * ε) = (-1 : ℂ) := by
  have : (ε : ℂ) * ε = 1 := by exact_mod_cast h
  linear_combination (I * I) * this + I_sq

omit [CompleteSpace E] in
/-- **The corrected part obeys Schrödinger's equation up to the rest.** -/
theorem nearly (H : E →L[ℂ] E) {ε : ℝ} (hε : ε * ε = 1) {θ b : ℝ → ℝ} {θ' b' s : ℝ} {X P : ℝ → E} {r : E}
    (hθ : HasDerivAt θ θ' s) (hb : HasDerivAt b b' s) (one : b s * θ' = 1)
    (hX : HasDerivAt X ((θ' : ℂ) • P s) s) (hP : HasDerivAt P (-((θ' : ℂ) • X s) - ((b s : ℝ) : ℂ) • H (X s) - r) s) :
    HasDerivAt (near H ε θ b X P) ((-(I * ε * (b s / 2))) • H (near H ε θ b X P s) + exp (I * ε * θ s) • rest H ε (b s) b' (X s) (P s) r) s := by
  have hz : HasDerivAt (fun s => exp (I * ε * θ s)) (exp (I * ε * θ s) * (I * ε * θ')) s := by
    have := (hθ.ofReal_comp.const_mul (I * ε)).cexp
    exact this
  have hc : HasDerivAt (fun s => ((b s ^ 2 / 8 : ℝ) : ℂ)) ((2 * b s * b' / 8 : ℝ) : ℂ) s := by
    have := ((hb.pow 2).div_const 8).ofReal_comp
    convert this using 1; push_cast; ring
  have hm : HasDerivAt (fun s => H (X s - (I * ε) • P s)) (H ((θ' : ℂ) • P s - (I * ε) • (-((θ' : ℂ) • X s) - ((b s : ℝ) : ℂ) • H (X s) - r))) s := by
    have := applied (hasDerivAt_const s H) (hX.sub (hP.const_smul (I * ε)))
    simpa using this
  have hw := hz.smul (((hX.add (hP.const_smul (I * ε))).const_smul (1 / 2 : ℂ)).add (hc.smul hm))
  convert hw using 1
  have j := unit hε
  have o : ((b s : ℝ) : ℂ) * θ' = 1 := by exact_mod_cast one
  simp only [near, rest, map_add, map_sub, map_smul, map_neg, Pi.add_apply, Pi.smul_apply, Pi.smul_apply']
  generalize exp (I * ε * θ s) = z
  generalize X s = x
  generalize P s = p
  push_cast
  linear_combination (norm := module) (-(z * θ' / 2) * j) • p + (-(z * (I * ε) * b s / 4) * o) • H x + (-(z * b s / 8) * ((1 - (I * ε) * (I * ε)) * o + j)) • H p

/-- The two parts without their phases. -/
noncomputable def half (ε : ℝ) (x p : E) : E := (1 / 2 : ℂ) • (x + (I * ε) • p)

theorem norm_sign {ε : ℝ} (h : ε * ε = 1) : ‖(I * ε : ℂ)‖ = 1 := by
  rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
  exact (abs_eq (by norm_num)).mpr (mul_self_eq_one_iff.mp h)

theorem norm_phase (ε t : ℝ) : ‖exp (I * ε * t)‖ = 1 := by
  rw [show I * ε * t = ((ε * t : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

omit [CompleteSpace E] in
theorem both (x p : E) (ε : ℝ) : x = half ε x p + half (-ε) x p := by
  unfold half; push_cast; module

omit [CompleteSpace E] in
/-- The rest is as small as e if b³, b b' and the disturbance are. -/
theorem small_rest (H : E →L[ℂ] E) {ε b b' e : ℝ} (hε : ε * ε = 1) {x p r : E} (b0 : 0 ≤ b) (b1 : b ≤ 1) (h1 : |b * b'| ≤ e) (h3 : b ^ 3 ≤ e)
    (hr : ‖r‖ ≤ e * ‖x‖) : ‖rest H ε b b' x p r‖ ≤ (1 + ‖H‖) ^ 2 * e * (‖half ε x p‖ + ‖half (-ε) x p‖) := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans h1
  have h0 := norm_nonneg H
  let β := half (-ε) x p
  have hβ : x - (I * ε) • p = (2 : ℂ) • β := by simp only [β, half]; push_cast; module
  set N := ‖half ε x p‖ + ‖half (-ε) x p‖ with hN
  have nβ : ‖β‖ ≤ N := by rw [hN]; exact le_add_of_nonneg_left (norm_nonneg _)
  have N0 : 0 ≤ N := by rw [hN]; positivity
  have nx : ‖x‖ ≤ N := by
    calc ‖x‖ = ‖half ε x p + half (-ε) x p‖ := by rw [← both x p ε]
      _ ≤ N := norm_add_le _ _
  have nr : ‖r‖ ≤ e * N := hr.trans (mul_le_mul_of_nonneg_left nx e0)
  have hH : ∀ y, ‖H y‖ ≤ ‖H‖ * ‖y‖ := H.le_opNorm
  have eq : rest H ε b b' x p r = (-(I * ε / 2)) • r + ((b * b' / 2 : ℝ) : ℂ) • H β + (I * ε * (b ^ 3 / 8 : ℝ)) • H (H (x + β)) + (I * ε * (b ^ 2 / 8 : ℝ)) • H r := by
    simp only [rest, hβ, map_add, map_smul]; push_cast; module
  have s1 := norm_sign hε
  have t1 : ‖(-(I * ε / 2)) • r‖ ≤ 1 / 2 * (e * N) := by
    rw [norm_smul, norm_neg, norm_div, s1]; norm_num; linarith
  have t2 : ‖((b * b' / 2 : ℝ) : ℂ) • H β‖ ≤ e / 2 * (‖H‖ * N) := by
    rw [norm_smul, norm_real, Real.norm_eq_abs, abs_div, abs_two]
    exact mul_le_mul (by linarith) ((hH β).trans (mul_le_mul_of_nonneg_left nβ h0)) (norm_nonneg _) (by linarith)
  have t3 : ‖(I * ε * (b ^ 3 / 8 : ℝ)) • H (H (x + β))‖ ≤ e / 8 * (‖H‖ * (‖H‖ * (2 * N))) := by
    rw [norm_smul, norm_mul, s1, one_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul (by linarith) ((hH _).trans (mul_le_mul_of_nonneg_left ((hH _).trans (mul_le_mul_of_nonneg_left ?_ h0)) h0)) (norm_nonneg _) (by linarith)
    exact (norm_add_le _ _).trans (by linarith)
  have t4 : ‖(I * ε * (b ^ 2 / 8 : ℝ)) • H r‖ ≤ 1 / 8 * (‖H‖ * (e * N)) := by
    rw [norm_smul, norm_mul, s1, one_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul ?_ ((hH r).trans (mul_le_mul_of_nonneg_left nr h0)) (norm_nonneg _) (by norm_num)
    have : b ^ 2 ≤ 1 := pow_le_one₀ b0 b1
    linarith
  rw [eq]
  have eN := mul_nonneg e0 N0
  have n1 := norm_add_le ((-(I * ε / 2)) • r + ((b * b' / 2 : ℝ) : ℂ) • H β + (I * ε * (b ^ 3 / 8 : ℝ)) • H (H (x + β))) ((I * ε * (b ^ 2 / 8 : ℝ)) • H r)
  have n2 := norm_add_le ((-(I * ε / 2)) • r + ((b * b' / 2 : ℝ) : ℂ) • H β) ((I * ε * (b ^ 3 / 8 : ℝ)) • H (H (x + β)))
  have n3 := norm_add_le ((-(I * ε / 2)) • r) (((b * b' / 2 : ℝ) : ℂ) • H β)
  nlinarith [mul_nonneg h0 eN, mul_nonneg (mul_nonneg h0 h0) eN]

/-- **All parts share one time.** Take X' = θ'P and P' = -θ'X - bHX - R from the
    size a on, where b θ' = 1, b goes to zero, and b³, b b' and R/X add up to
    something finite. Then each of the two turning parts follows Schrödinger's
    equation with the energy H in the time τ, where τ' = b/2, up to an error that
    dies out. The part with ε = -1 runs through the same time backwards. If both
    limits are zero, the state is zero. -/
theorem shared {H : E →L[ℂ] E} (sa : (H : E →ₗ[ℂ] E).IsSymmetric) {θ θ' b b' τ G e : ℝ → ℝ} {X P R : ℝ → E} {a g : ℝ}
    (hθ : ∀ s, a ≤ s → HasDerivAt θ (θ' s) s) (hb : ∀ s, a ≤ s → HasDerivAt b (b' s) s) (hτ : ∀ s, a ≤ s → HasDerivAt τ (b s / 2) s)
    (hG : ∀ s, a ≤ s → HasDerivAt G (e s) s) (hg : ∀ s, a ≤ s → G s ≤ g) (one : ∀ s, a ≤ s → b s * θ' s = 1)
    (b0 : ∀ s, a ≤ s → 0 ≤ b s) (blim : Tendsto b atTop (𝓝 0)) (h1 : ∀ s, a ≤ s → |b s * b' s| ≤ e s) (h3 : ∀ s, a ≤ s → b s ^ 3 ≤ e s)
    (hX : ∀ s, a ≤ s → HasDerivAt X ((θ' s : ℂ) • P s) s)
    (hP : ∀ s, a ≤ s → HasDerivAt P (-((θ' s : ℂ) • X s) - ((b s : ℝ) : ℂ) • H (X s) - R s) s) (hR : ∀ s, a ≤ s → ‖R s‖ ≤ e s * ‖X s‖) :
    ∃ L : ℝ → E, (∀ ε : ℝ, ε * ε = 1 → Tendsto (fun s => part ε θ X P s - turn H (ε * τ s) (L ε)) atTop (𝓝 0)) ∧
      (L 1 = 0 → L (-1) = 0 → ∀ᶠ s in atTop, X s = 0 ∧ P s = 0) := by
  have h0 := norm_nonneg H
  -- from some size on, b is small
  have ev1 : ∀ᶠ s in atTop, b s ≤ 1 := (blim.eventually_lt_const one_pos).mono fun s h => h.le
  have ev2 : ∀ᶠ s in atTop, b s ^ 2 * ‖H‖ ≤ 2 := by
    have : Tendsto (fun s => b s ^ 2 * ‖H‖) atTop (𝓝 (0 ^ 2 * ‖H‖)) := (blim.pow 2).mul_const _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at this
    exact (this.eventually_lt_const two_pos).mono fun s h => h.le
  obtain ⟨a₁, ha₁⟩ := eventually_atTop.mp ((ev1.and ev2).and (eventually_ge_atTop a))
  -- the corrected parts, seen from the turning frame
  let y : ℝ → ℝ → E := fun ε s => turn H (-(ε * τ s)) (near H ε θ b X P s)
  let N : ℝ → ℝ := fun s => ‖half 1 (X s) (P s)‖ + ‖half (-1) (X s) (P s)‖
  have Nε : ∀ {ε : ℝ}, ε * ε = 1 → ∀ s, ‖half ε (X s) (P s)‖ + ‖half (-ε) (X s) (P s)‖ = N s := fun {ε} h s => by
    rcases mul_self_eq_one_iff.mp h with rfl | rfl
    · rfl
    · simp only [N, neg_neg]; ring
  have dy : ∀ {ε : ℝ}, ε * ε = 1 → ∀ s, a₁ ≤ s → ∃ d : E, HasDerivAt (y ε) d s ∧ ‖d‖ ≤ (1 + ‖H‖) ^ 2 * e s * N s := fun {ε} h s hs => by
    obtain ⟨⟨k1, -⟩, as⟩ := ha₁ s hs
    have d1 := nearly H h (hθ s as) (hb s as) (one s as) (hX s as) (hP s as)
    have d2 := seen H d1 ((hτ s as).const_mul ε).neg
    refine ⟨_, d2, ?_⟩
    rw [norm_turn sa]
    have : (-(I * ε * (b s / 2))) • H (near H ε θ b X P s) + exp (I * ε * θ s) • rest H ε (b s) (b' s) (X s) (P s) (R s) -
        (I * ((-(ε * (b s / 2)) : ℝ) : ℂ)) • H (near H ε θ b X P s) = exp (I * ε * θ s) • rest H ε (b s) (b' s) (X s) (P s) (R s) := by
      push_cast; module
    rw [this, norm_smul, norm_phase, one_mul, ← Nε h s]
    exact small_rest H h (b0 s as) k1 (h1 s as) (h3 s as) (hR s as)
  -- the size of the corrected parts
  have big : ∀ s, a₁ ≤ s → N s ≤ 2 * (‖y 1 s‖ + ‖y (-1) s‖) := fun s hs => by
    obtain ⟨⟨-, k2⟩, -⟩ := ha₁ s hs
    have one' : ∀ {ε : ℝ}, ε * ε = 1 → ‖half ε (X s) (P s)‖ ≤ ‖y ε s‖ + b s ^ 2 * ‖H‖ / 4 * ‖half (-ε) (X s) (P s)‖ := fun {ε} h => by
      have eq : half ε (X s) (P s) = (half ε (X s) (P s) + ((b s ^ 2 / 4 : ℝ) : ℂ) • H (half (-ε) (X s) (P s))) - ((b s ^ 2 / 4 : ℝ) : ℂ) • H (half (-ε) (X s) (P s)) := by abel
      have ny : ‖y ε s‖ = ‖half ε (X s) (P s) + ((b s ^ 2 / 4 : ℝ) : ℂ) • H (half (-ε) (X s) (P s))‖ := by
        simp only [y]
        rw [norm_turn sa, near, norm_smul, norm_phase, one_mul]
        congr 1; simp only [half, map_smul, map_add, map_sub]; push_cast; module
      rw [ny]
      have t : ‖((b s ^ 2 / 4 : ℝ) : ℂ) • H (half (-ε) (X s) (P s))‖ ≤ b s ^ 2 * ‖H‖ / 4 * ‖half (-ε) (X s) (P s)‖ := by
        rw [norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left (H.le_opNorm (half (-ε) (X s) (P s))) (show 0 ≤ b s ^ 2 / 4 by positivity)
        linarith
      have := norm_sub_le (half ε (X s) (P s) + ((b s ^ 2 / 4 : ℝ) : ℂ) • H (half (-ε) (X s) (P s))) (((b s ^ 2 / 4 : ℝ) : ℂ) • H (half (-ε) (X s) (P s)))
      rw [← eq] at this
      linarith
    have q1 := one' (ε := 1) (by norm_num)
    have q2 := one' (ε := -1) (by norm_num)
    rw [neg_neg] at q2
    have p1 := norm_nonneg (half 1 (X s) (P s))
    have p2 := norm_nonneg (half (-1) (X s) (P s))
    have r1 : b s ^ 2 * ‖H‖ / 4 * ‖half (-1) (X s) (P s)‖ ≤ 1 / 2 * ‖half (-1) (X s) (P s)‖ := mul_le_mul_of_nonneg_right (by linarith) p2
    have r2 : b s ^ 2 * ‖H‖ / 4 * ‖half 1 (X s) (P s)‖ ≤ 1 / 2 * ‖half 1 (X s) (P s)‖ := mul_le_mul_of_nonneg_right (by linarith) p1
    simp only [N]; linarith
  choose! d₁ hd₁ using dy (ε := 1) (by norm_num)
  choose! d₂ hd₂ using dy (ε := -1) (by norm_num)
  have e0 : ∀ s, a₁ ≤ s → 0 ≤ e s := fun s hs => (abs_nonneg _).trans (h1 s (ha₁ s hs).2)
  obtain ⟨L, hL, zero⟩ := Settle.settles (F := E × E) (y := fun s => (y 1 s, y (-1) s)) (y' := fun s => (d₁ s, d₂ s)) (G := G) (e := e) (c := 4 * (1 + ‖H‖) ^ 2) (a := a₁) (g := g)
    (by positivity) (fun s hs => (hd₁ s hs).1.prodMk (hd₂ s hs).1) (fun s hs => hG s (ha₁ s hs).2) e0 (fun s hs => hg s (ha₁ s hs).2) fun s hs => by
      have m1 := norm_fst_le (y 1 s, y (-1) s)
      have m2 := norm_snd_le (y 1 s, y (-1) s)
      have k : 0 ≤ (1 + ‖H‖) ^ 2 * e s := mul_nonneg (by positivity) (e0 s hs)
      have n := (big s hs).trans (show 2 * (‖y 1 s‖ + ‖y (-1) s‖) ≤ 4 * ‖(y 1 s, y (-1) s)‖ by linarith)
      have := mul_le_mul_of_nonneg_left n k
      refine max_le ((hd₁ s hs).2.trans ?_) ((hd₂ s hs).2.trans ?_) <;> linarith
  -- the correction dies out
  have bN : ∃ K, ∀ᶠ s in atTop, N s ≤ K := by
    refine ⟨4 * (‖L‖ + 1), ?_⟩
    filter_upwards [hL.norm.eventually_lt_const (lt_add_one ‖L‖), eventually_ge_atTop a₁] with s hs hs'
    have m1 := norm_fst_le (y 1 s, y (-1) s)
    have m2 := norm_snd_le (y 1 s, y (-1) s)
    linarith [big s hs']
  obtain ⟨K, hK⟩ := bN
  have cor : ∀ {ε : ℝ}, ε * ε = 1 → Tendsto (fun s => part ε θ X P s - near H ε θ b X P s) atTop (𝓝 0) := fun {ε} h => by
    refine squeeze_zero_norm' (a := fun s => b s ^ 2 * (‖H‖ * K)) ?_ ?_
    · filter_upwards [hK] with s hs
      have eq : part ε θ X P s - near H ε θ b X P s = (-(exp (I * ε * θ s) * ((b s ^ 2 / 4 : ℝ) : ℂ))) • H (half (-ε) (X s) (P s)) := by
        simp only [part, near, half, map_smul, map_add, map_sub]; push_cast; module
      rw [eq, norm_smul, norm_neg, norm_mul, norm_phase, one_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      have n : ‖half (-ε) (X s) (P s)‖ ≤ K := by
        have := Nε h s
        have := norm_nonneg (half ε (X s) (P s))
        linarith
      have m := (H.le_opNorm (half (-ε) (X s) (P s))).trans (mul_le_mul_of_nonneg_left n h0)
      have := mul_le_mul_of_nonneg_left m (show 0 ≤ b s ^ 2 / 4 by positivity)
      have pos : 0 ≤ b s ^ 2 * (‖H‖ * K) := mul_nonneg (by positivity) ((norm_nonneg _).trans m)
      linarith
    · have := (blim.pow 2).mul_const (‖H‖ * K)
      simpa using this
  have goes : ∀ {ε : ℝ}, ε * ε = 1 → ∀ l, Tendsto (y ε) atTop (𝓝 l) → Tendsto (fun s => part ε θ X P s - turn H (ε * τ s) l) atTop (𝓝 0) := fun {ε} h l hl => by
    have z : Tendsto (fun s => turn H (ε * τ s) (y ε s - l)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_turn sa]
      exact tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hl.sub_const l)
    have := (cor h).add z
    rw [add_zero] at this
    refine this.congr fun s => ?_
    simp only [y, map_sub, turn_back]; abel
  have l1 : Tendsto (y 1) atTop (𝓝 L.1) := (continuous_fst.tendsto L).comp hL
  have l2 : Tendsto (y (-1)) atTop (𝓝 L.2) := (continuous_snd.tendsto L).comp hL
  refine ⟨fun ε => if ε = 1 then L.1 else L.2, fun ε h => ?_, fun z1 z2 => ?_⟩
  · rcases mul_self_eq_one_iff.mp h with rfl | rfl
    · simpa using goes h _ l1
    · have : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [this, if_false]; exact goes h _ l2
  · have : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [if_true, this, if_false] at z1 z2
    have zz := zero (Prod.ext z1 z2)
    filter_upwards [eventually_ge_atTop a₁] with s hs
    have q := zz s hs
    have q1 : y 1 s = 0 := congrArg Prod.fst q
    have q2 : y (-1) s = 0 := congrArg Prod.snd q
    have n := big s hs
    rw [q1, q2, norm_zero, add_zero, mul_zero] at n
    have p1 := norm_nonneg (half 1 (X s) (P s))
    have p2 := norm_nonneg (half (-1) (X s) (P s))
    have w1 : half 1 (X s) (P s) = 0 := norm_eq_zero.mp (by simp only [N] at n; linarith)
    have w2 : half (-1) (X s) (P s) = 0 := norm_eq_zero.mp (by simp only [N] at n; linarith)
    refine ⟨by rw [both (X s) (P s) 1, w1, w2, add_zero], ?_⟩
    have : P s = (-I) • (half 1 (X s) (P s) - half (-1) (X s) (P s)) := by
      simp only [half]; push_cast
      linear_combination (norm := module) I_sq • P s
    rw [this, w1, w2, sub_zero, smul_zero]

#print axioms turn_back
#print axioms seen
#print axioms schroedinger
#print axioms norm_turn
#print axioms nearly
#print axioms small_rest
#print axioms shared
end Shared
