import Inlight

/- **The strength of light.** In `Inlight` the hand of a wave takes out one quantum with the strength one. Real light acts more strongly if there are more quanta: the strength grows like the root of their number. Here every wave has a strength `r i`, an operator that changes little when one quantum is taken out. The energy of the interaction is `pull`. The result is the same as before, with one more thing in each history: the strength of every wave is nearly a number there, and the matter obeys Schrödinger's equation with a classical wave of this strength. All errors are written out. `Truelight` uses this for the waves of a field. -/
namespace Strength
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Within Unfolds Matched Allwaves Inlight ContinuousLinearMap
open Anyroom (mink minks turn_conj reverse)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*} {J : Type*} [Fintype J] {A : Type*} [Fintype A] {L : ℕ} {Y : V →L[ℂ] V}

section sums

/-- Lengths of sums of three parts. -/
theorem mink3 {p q u r : J → ℝ} {P Q R : ℝ} (P0 : 0 ≤ P) (Q0 : 0 ≤ Q) (R0 : 0 ≤ R) (p0 : ∀ j, 0 ≤ p j) (q0 : ∀ j, 0 ≤ q j) (r0 : ∀ j, 0 ≤ r j) (h : ∀ j, r j ≤ p j + q j + u j) (hp : ∑ j, p j ^ 2 ≤ P ^ 2) (hq : ∑ j, q j ^ 2 ≤ Q ^ 2) (hu : ∑ j, u j ^ 2 ≤ R ^ 2) : ∑ j, r j ^ 2 ≤ (P + Q + R) ^ 2 :=
  mink (add_nonneg P0 Q0) R0 r0 h (mink P0 Q0 (fun j => add_nonneg (p0 j) (q0 j)) (fun _ => le_rfl) hp hq) hu

theorem cs {f g : J → ℝ} {F G : ℝ} (F0 : 0 ≤ F) (G0 : 0 ≤ G) (hf : ∑ j, f j ^ 2 ≤ F ^ 2) (hg : ∑ j, g j ^ 2 ≤ G ^ 2) : ∑ j, f j * g j ≤ F * G := by
  have a := Real.sqrt_le_sqrt hf
  have b := Real.sqrt_le_sqrt hg
  rw [Real.sqrt_sq F0] at a
  rw [Real.sqrt_sq G0] at b
  exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g).trans (mul_le_mul a b (Real.sqrt_nonneg _) F0)

omit [CompleteSpace V] in
theorem sq_inner (u : V) : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast

theorem pairs_sum (X X' : A → V →L[ℂ] V) (u : V) : ⟪u, (∑ a, adjoint (X a) * X' a) u⟫_ℂ = ∑ a, ⟪X a u, X' a u⟫_ℂ := by
  rw [ContinuousLinearMap.sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [ContinuousLinearMap.mul_apply, adjoint_inner_right]

/-- What `Allwaves.compared` says about one pair of operators, it says about the sum over finitely many pairs. -/
theorem seen_sum {χ : J → V} {Φ : V} {P : (V →L[ℂ] V) → Prop} (seen : ∀ (X X' : V →L[ℂ] V) (z : ℂ) (r : ℝ), (∀ Y, P Y → ‖⟪X (Y Φ), X' (Y Φ)⟫_ℂ - z‖ ≤ r) → ‖∑ j, ⟪X (χ j), X' (χ j)⟫_ℂ - z‖ ≤ r) (X X' : A → V →L[ℂ] V) (z : ℂ) (r : ℝ)
    (h : ∀ Y, P Y → ‖∑ a, ⟪X a (Y Φ), X' a (Y Φ)⟫_ℂ - z‖ ≤ r) : ‖∑ j, ∑ a, ⟪X a (χ j), X' a (χ j)⟫_ℂ - z‖ ≤ r := by
  have := seen 1 (∑ a, adjoint (X a) * X' a) z r fun Y hY => by
    rw [ContinuousLinearMap.one_apply, pairs_sum]
    exact h Y hY
  simpa only [ContinuousLinearMap.one_apply, pairs_sum] using this

/-- The same for sums of squares of lengths. -/
theorem squares {χ : J → V} {Φ : V} {P : (V →L[ℂ] V) → Prop} (seen : ∀ (X X' : V →L[ℂ] V) (z : ℂ) (r : ℝ), (∀ Y, P Y → ‖⟪X (Y Φ), X' (Y Φ)⟫_ℂ - z‖ ≤ r) → ‖∑ j, ⟪X (χ j), X' (χ j)⟫_ℂ - z‖ ≤ r) (X : A → V →L[ℂ] V) {r : ℝ}
    (h : ∀ Y, P Y → ∑ a, ‖X a (Y Φ)‖ ^ 2 ≤ r) : ∑ j, ∑ a, ‖X a (χ j)‖ ^ 2 ≤ r := by
  have e : ∀ u : V, ∑ a, ⟪X a u, X a u⟫_ℂ = ((∑ a, ‖X a u‖ ^ 2 : ℝ) : ℂ) := fun u => by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ => sq_inner _
  have := seen_sum seen X X 0 r fun Y hY => by
    rw [sub_zero, e, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact h Y hY
  simp only [e] at this
  rw [sub_zero, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
  exact this

omit [CompleteSpace V] in
/-- Two families of states that are near each other show nearly the same. -/
theorem near_sum (B : V →L[ℂ] V) {u v : A → V} {ν : ℝ} (ν0 : 0 ≤ ν) (hu : ∑ a, ‖u a‖ ^ 2 ≤ 1) (hv : ∑ a, ‖v a‖ ^ 2 ≤ 1) (h : ∑ a, ‖u a - v a‖ ^ 2 ≤ ν ^ 2) : ‖∑ a, ⟪u a, B (u a)⟫_ℂ - ∑ a, ⟪v a, B (v a)⟫_ℂ‖ ≤ 2 * ν * ‖B‖ := by
  rw [← Finset.sum_sub_distrib]
  have each : ∀ a, ‖⟪u a, B (u a)⟫_ℂ - ⟪v a, B (v a)⟫_ℂ‖ ≤ ‖B‖ * (‖u a - v a‖ * ‖u a‖) + ‖B‖ * (‖v a‖ * ‖u a - v a‖) := fun a => by
    have e : ⟪u a, B (u a)⟫_ℂ - ⟪v a, B (v a)⟫_ℂ = ⟪u a - v a, B (u a)⟫_ℂ + ⟪v a, B (u a - v a)⟫_ℂ := by
      rw [map_sub, inner_sub_left, inner_sub_right]
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (B.le_opNorm (u a)) (norm_nonneg _)).trans_eq (by ring))
    · exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (B.le_opNorm (u a - v a)) (norm_nonneg _)).trans_eq (by ring))
  refine (norm_sum_le_of_le _ fun a _ => each a).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have c1 := cs ν0 zero_le_one h (by rw [one_pow]; exact hu)
  have c2 := cs zero_le_one ν0 (by rw [one_pow]; exact hv) h
  nlinarith [norm_nonneg B, mul_le_mul_of_nonneg_left c1 (norm_nonneg B), mul_le_mul_of_nonneg_left c2 (norm_nonneg B)]

end sums

section steps
variable {c : ι → V →L[ℂ] V}

theorem iso_inner {C : V →L[ℂ] V} (iso : adjoint C * C = 1) (x y : V) : ⟪C x, C y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← adjoint_inner_right, ← ContinuousLinearMap.mul_apply, iso, ContinuousLinearMap.one_apply]

/-- An operator with `C† C = 1` keeps every length. -/
theorem same_len {C : V →L[ℂ] V} (iso : adjoint C * C = 1) (x : V) : ‖C x‖ = ‖x‖ := by
  have e := iso_inner iso x x
  rw [sq_inner, sq_inner] at e
  have e' : ‖C x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e'

theorem pow_whole {C : V →L[ℂ] V} (iso : adjoint C * C = 1) (l : ℕ) : adjoint (C ^ l) * C ^ l = 1 := by
  induction l with
  | zero => rw [pow_zero, mul_one]; exact star_one _
  | succ l ih => rw [pow_succ, reverse, mul_assoc, ← mul_assoc (adjoint (C ^ l)), ih, one_mul, iso]

/-- Steps that keep every length: any product of them keeps every length. -/
theorem word_whole [DecidableEq ι] (iso : ∀ i, adjoint (c i) * c i = 1) {s' : Finset ι} (hY : Word c L s' Y) : adjoint Y * Y = 1 := by
  induction hY with
  | none => rw [mul_one]; exact star_one _
  | @more s' k l Y _ _ _ ih => rw [reverse, mul_assoc, ← mul_assoc (adjoint (c k ^ l)), pow_whole (iso k), one_mul, ih]

omit [CompleteSpace V] in
/-- A law that turns every step evenly turns any product of steps evenly. -/
theorem word_rate [DecidableEq ι] {U₀ : ℝ → V ≃ₗᵢ[ℂ] V} {α : ι → ℝ} (ticks : ∀ i t x, c i (U₀ t x) = turn (α i * t) • U₀ t (c i x)) {s' : Finset ι} (hY : Word c L s' Y) : ∃ r : ℝ, ∀ t x, Y (U₀ t x) = turn (r * t) • U₀ t (Y x) := by
  induction hY with
  | none => exact ⟨0, fun t x => by simp [turn]⟩
  | @more s' k l Y _ _ _ ih =>
    obtain ⟨r, hr⟩ := ih
    have p : ∀ (l : ℕ) t x, (c k ^ l) (U₀ t x) = turn (l * α k * t) • U₀ t ((c k ^ l) x) := fun l t x => turn_steps (ticks k) l t x
    refine ⟨r + l * α k, fun t x => ?_⟩
    rw [ContinuousLinearMap.mul_apply, hr, map_smul, p, smul_smul, ← turn_add, ContinuousLinearMap.mul_apply]
    congr 2
    ring

/-- **Some quanta are put in, and then one is taken out.** The steps `c k` put quanta into the waves, and `a` takes one out of the wave `i`. The order matters only for the part of the state in which the wave `i` is empty. -/
theorem word_gap [DecidableEq ι] {a : V →L[ℂ] V} {i : ι} (iso : ∀ k, adjoint (c k) * c k = 1) (com : ∀ j k, c j * c k = c k * c j) (ac : a * c i = 1) (free : ∀ k, k ≠ i → c k * a = a * c k) {s' : Finset ι} (hY : Word c L s' Y) (x : V) : ‖(Y * a - a * Y) x‖ ≤ ‖x - c i (a x)‖ := by
  induction hY with
  | none => rw [one_mul, mul_one, sub_self, ContinuousLinearMap.zero_apply, norm_zero]; exact norm_nonneg _
  | @more s' k l Y hk hl hY ih =>
    by_cases e : k = i
    · subst e
      have ca : a * Y = Y * a := (Anyclocks.word_com (fun j hj => (free j fun jk => hk (jk ▸ hj)).symm) hY).eq
      have cc : c k * Y = Y * c k := (Anyclocks.word_com (fun j _ => com k j) hY).eq
      cases l with
      | zero => rw [pow_zero, one_mul, ← ca, sub_self, ContinuousLinearMap.zero_apply, norm_zero]; exact norm_nonneg _
      | succ l =>
        have a1 : a * (c k ^ (l + 1) * Y) = c k ^ l * Y := by rw [pow_succ', ← mul_assoc, ← mul_assoc, ac, one_mul]
        have a2 : c k ^ (l + 1) * Y * a = c k ^ l * Y * (c k * a) := by
          rw [pow_succ, mul_assoc (c k ^ l), cc]
          simp only [mul_assoc]
        have e1 : c k ^ (l + 1) * Y * a - a * (c k ^ (l + 1) * Y) = c k ^ l * Y * (c k * a - 1) := by rw [a1, a2, mul_sub, mul_one]
        rw [e1, ContinuousLinearMap.mul_apply, same_len (word_whole iso (Word.more hk (Nat.lt_of_succ_lt hl) hY)), ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, norm_sub_rev]
    · have ck : c k ^ l * a = a * c k ^ l := (Commute.pow_left (show Commute (c k) a from free k e) l).eq
      have e1 : c k ^ l * Y * a - a * (c k ^ l * Y) = c k ^ l * (Y * a - a * Y) := by
        rw [mul_sub, ← mul_assoc (c k ^ l) a Y, ck]
        simp only [mul_assoc]
      rw [e1, ContinuousLinearMap.mul_apply, same_len (pow_whole (iso k) l)]
      exact ih

omit [CompleteSpace V] in
theorem pow_slow {C r : V →L[ℂ] V} {η : ℝ} (small : ‖C‖ ≤ 1) (hη : ‖C * r - r * C‖ ≤ η) (l : ℕ) : ‖C ^ l * r - r * C ^ l‖ ≤ l * η := by
  have η0 : 0 ≤ η := (norm_nonneg _).trans hη
  induction l with
  | zero => simp
  | succ l ih =>
    have e : C ^ (l + 1) * r - r * C ^ (l + 1) = C ^ l * (C * r - r * C) + (C ^ l * r - r * C ^ l) * C := by
      rw [pow_succ]
      noncomm_ring
    have p : ‖C ^ l‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact Foretold.pow_small (Anyclocks.below small) l v
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have a := (norm_mul_le (C ^ l) (C * r - r * C)).trans (mul_le_mul p hη (norm_nonneg _) zero_le_one)
    have b := (norm_mul_le (C ^ l * r - r * C ^ l) C).trans (mul_le_mul ih small (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg l) η0))
    push_cast
    linarith

omit [CompleteSpace V] in
/-- **A strength changes little over many steps.** If one step of the wave `i` changes `r` by at most `η`, and the steps of the other waves do not change it, then steps of all waves, each made at most `L` times, change it by at most `L η`. -/
theorem word_slow [DecidableEq ι] {r : V →L[ℂ] V} {i : ι} {η : ℝ} (small : ∀ k, ‖c k‖ ≤ 1) (hη : ‖c i * r - r * c i‖ ≤ η) (alien : ∀ k, k ≠ i → c k * r = r * c k) {s' : Finset ι} (hY : Word c (L + 1) s' Y) : ‖Y * r - r * Y‖ ≤ L * η := by
  have η0 : 0 ≤ η := (norm_nonneg _).trans hη
  induction hY with
  | none => rw [one_mul, mul_one, sub_self, norm_zero]; positivity
  | @more s' k l Y hk hl hY ih =>
    have pk : ‖c k ^ l‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact Foretold.pow_small (Anyclocks.below (small k)) l v
    by_cases e : k = i
    · subst e
      have cr : r * Y = Y * r := (Anyclocks.word_com (fun j hj => (alien j fun jk => hk (jk ▸ hj)).symm) hY).eq
      have e1 : c k ^ l * Y * r - r * (c k ^ l * Y) = (c k ^ l * r - r * c k ^ l) * Y := by
        rw [show c k ^ l * Y * r = c k ^ l * (r * Y) by rw [mul_assoc, cr]]
        noncomm_ring
      have Y1 : ‖Y‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact Anyclocks.word_small small hY v
      rw [e1]
      refine (norm_mul_le _ _).trans ?_
      have := mul_le_mul (pow_slow (small k) hη l) Y1 (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg l) η0)
      have ll : (l : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp hl
      nlinarith
    · have ck : c k ^ l * r = r * c k ^ l := (Commute.pow_left (show Commute (c k) r from alien k e) l).eq
      have e1 : c k ^ l * Y * r - r * (c k ^ l * Y) = c k ^ l * (Y * r - r * Y) := by
        rw [mul_sub, ← mul_assoc (c k ^ l) r Y, ck]
        simp only [mul_assoc]
      rw [e1]
      refine (norm_mul_le _ _).trans ?_
      have := mul_le_mul pk ih (norm_nonneg _) zero_le_one
      linarith

/-- If the reverse of a hand points nearly at the mirror image of `w`, the hand points nearly at `w`. -/
theorem forth {a : V →L[ℂ] V} (full : a * adjoint a = 1) (small : ‖a‖ ≤ 1) (u : V) {w : ℂ} (hw : ‖w‖ = 1) : ‖a u - w • u‖ ≤ ‖adjoint a u - conj w • u‖ := by
  have := Anyroom.mirror small full u (z := conj w) (by rw [RCLike.norm_conj, hw])
  rwa [Complex.conj_conj] at this

end steps

section law
variable {U₀ U : ℝ → V ≃ₗᵢ[ℂ] V} {H : ℝ → V →L[ℂ] V} {r : ℝ}

/-- **How far two laws lead apart, for several operators at once.** This is `Inlight.drift` with one operator `C j` for each state. All of them are turned by `U₀` at one rate. -/
theorem drifts {M : J → ℝ → V ≃ₗᵢ[ℂ] V} {K : J → ℝ → V →L[ℂ] V} {C : J → V →L[ℂ] V} (hU : Evolves U₀ U H) (hM : ∀ j, Evolves U₀ (M j) (K j)) (paced : ∀ j t x, C j (U₀ t x) = turn (r * t) • U₀ t (C j x)) (x : J → V) {k : ℝ} (k0 : 0 ≤ k) {T : ℝ} (T0 : 0 ≤ T)
    (bound : ∀ t, 0 ≤ t → t ≤ T → ∑ j, ‖(C j * H t - K j t * C j) (U t (x j))‖ ^ 2 ≤ k ^ 2) : ∑ j, ‖C j (U T (x j)) - turn (r * T) • M j T (C j (x j))‖ ^ 2 ≤ (T * k) ^ 2 := by
  set d : J → V := fun j => C j (U T (x j)) - turn (r * T) • M j T (C j (x j)) with hd
  set z : J → V := fun j => (M j T).symm (d j) with hz
  set D := √(∑ j, ‖d j‖ ^ 2) with hD
  have D0 : 0 ≤ D := Real.sqrt_nonneg _
  have DD : D ^ 2 = ∑ j, ‖d j‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let F : ℝ → ℂ := fun t => ∑ j, ⟪(U₀ t).symm (M j t (z j)), C j ((U₀ t).symm (U t (x j)))⟫_ℂ
  let F' : ℝ → ℂ := fun t => ∑ j, (-Complex.I * conj (turn (r * t))) * ⟪M j t (z j), (C j * H t - K j t * C j) (U t (x j))⟫_ℂ
  have der : ∀ t, HasDerivAt F (F' t) t := fun t => by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have a := (hM j).moves (z j) t
    have c := ((C j).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hU.moves (x j) t)
    refine (a.inner ℂ c).congr_deriv ?_
    show ⟪(U₀ t).symm (M j t (z j)), C j (-Complex.I • (U₀ t).symm (H t (U t (x j))))⟫_ℂ + ⟪-Complex.I • (U₀ t).symm (K j t (M j t (z j))), C j ((U₀ t).symm (U t (x j)))⟫_ℂ = _
    have sym : ⟪K j t (M j t (z j)), C j (U t (x j))⟫_ℂ = ⟪M j t (z j), K j t (C j (U t (x j)))⟫_ℂ := by
      nth_rw 1 [← (hM j).sym t]
      rw [adjoint_inner_left]
    rw [map_smul, paced_back (paced j), paced_back (paced j), inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, sym, ContinuousLinearMap.sub_apply, inner_sub_right, map_neg, Complex.conj_I]
    show _ = (-Complex.I * conj (turn (r * t))) * (⟪M j t (z j), C j (H t (U t (x j)))⟫_ℂ - ⟪M j t (z j), K j t (C j (U t (x j)))⟫_ℂ)
    ring
  have zz : ∀ j, ‖z j‖ = ‖d j‖ := fun j => LinearIsometryEquiv.norm_map _ _
  have le : ∀ t ∈ Set.Icc 0 T, ‖F' t‖ ≤ D * k := fun t ht => by
    have one : ‖-Complex.I * conj (turn (r * t))‖ = 1 := by rw [norm_mul, norm_neg, Complex.norm_I, RCLike.norm_conj, turn_norm, one_mul]
    refine (norm_sum_le_of_le (f := fun j => (-Complex.I * conj (turn (r * t))) * ⟪M j t (z j), (C j * H t - K j t * C j) (U t (x j))⟫_ℂ) (n := fun j => ‖d j‖ * ‖(C j * H t - K j t * C j) (U t (x j))‖) _ fun j _ => ?_).trans ?_
    · rw [norm_mul, one, one_mul]
      show _ ≤ ‖d j‖ * _
      rw [← zz, ← LinearIsometryEquiv.norm_map (M j t) (z j)]
      exact norm_inner_le_norm _ _
    · refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul_of_nonneg_left ?_ D0)
      rw [← Real.sqrt_sq k0]
      exact Real.sqrt_le_sqrt (bound t ht.1 ht.2)
  have m := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => (der t).hasDerivWithinAt) le (Set.left_mem_Icc.mpr T0) (Set.right_mem_Icc.mpr T0)
  rw [sub_zero, Real.norm_of_nonneg T0] at m
  have e : F T - F 0 = conj (turn (r * T)) * ((D ^ 2 : ℝ) : ℂ) := by
    have tt : conj (turn (r * T)) * turn (r * T) = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, turn_norm]; simp
    rw [DD, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have a : ⟪(U₀ T).symm (M j T (z j)), C j ((U₀ T).symm (U T (x j)))⟫_ℂ = conj (turn (r * T)) * ⟪d j, C j (U T (x j))⟫_ℂ := by
      rw [paced_back (paced j), inner_smul_right, LinearIsometryEquiv.inner_map_map, hz, LinearIsometryEquiv.apply_symm_apply]
    have c : ⟪(U₀ 0).symm (M j 0 (z j)), C j ((U₀ 0).symm (U 0 (x j)))⟫_ℂ = ⟪d j, M j T (C j (x j))⟫_ℂ := by
      rw [(hM j).start, hU.start, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, ← LinearIsometryEquiv.inner_map_map (M j T), hz, LinearIsometryEquiv.apply_symm_apply]
    have n : ((‖d j‖ ^ 2 : ℝ) : ℂ) = ⟪d j, C j (U T (x j))⟫_ℂ - turn (r * T) * ⟪d j, M j T (C j (x j))⟫_ℂ := by
      rw [← inner_smul_right, ← inner_sub_right]
      show _ = ⟪d j, d j⟫_ℂ
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [a, c, n, mul_sub, ← mul_assoc, tt, one_mul]
  rw [e, norm_mul, RCLike.norm_conj, turn_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at m
  have : D ≤ T * k := by
    by_cases h0 : D = 0
    · rw [h0]; positivity
    · have pos : 0 < D := lt_of_le_of_ne D0 (Ne.symm h0)
      refine le_of_mul_le_mul_left ?_ pos
      calc D * D = D ^ 2 := (sq D).symm
        _ ≤ _ := m
        _ = _ := by ring
  show ∑ j, ‖d j‖ ^ 2 ≤ _
  rw [← DD]
  exact pow_le_pow_left₀ D0 this 2

end law

section strength
variable {U₀ U : ℝ → V ≃ₗᵢ[ℂ] V} {b v r : ι → V →L[ℂ] V} {ω : ι → ℝ} {η κ : ℝ} {s : Finset ι} {Φ : V} {q : A → V →L[ℂ] V}

/-- **The energy with which matter and waves act on each other, with a strength.** With the wave `i`, the matter takes up a quantum and does `v i`, as strongly as the strength `r i` of the wave says. Or it gives a quantum, as strongly as the strength of the wave says afterwards, and does the reverse of `v i`. -/
noncomputable def pull (b v r : ι → V →L[ℂ] V) (s : Finset ι) : V →L[ℂ] V := ∑ i ∈ s, (v i * b i * r i + adjoint (v i * b i * r i))

theorem pull_sym (b v r : ι → V →L[ℂ] V) (s : Finset ι) : adjoint (pull b v r s) = pull b v r s := sum_sym _ _

/-- **Matter and waves that act on each other with a strength.** The first seven lines are those of `Inlight.Coupled`: the hands `b i` belong to the waves, the operators `v i` to the matter, and the law `U₀` without the interaction turns the hands evenly.

* `real`, `capped`: the strength `r i` of the wave `i` can be measured, and it is at most one. So `v i` is the action of the matter at the greatest strength.
* `inert`, `alien`: the strength of a wave leaves the matter and the hands of the other waves alone.
* `slow`: the strength of a wave changes by at most `η` when one quantum is taken out of it.
* `whole`: the law of the whole is `U`, and its additional energy `pull b v r s` does not depend on time. -/
structure Strong (U₀ U : ℝ → V ≃ₗᵢ[ℂ] V) (b v r : ι → V →L[ℂ] V) (ω : ι → ℝ) (η : ℝ) (s : Finset ι) : Prop where
  full : ∀ i, b i * adjoint (b i) = 1
  small : ∀ i, ‖b i‖ ≤ 1
  others : ∀ i j, b i * b j = b j * b i
  free : ∀ i j, i ≠ j → b i * adjoint (b j) = adjoint (b j) * b i
  apart : ∀ i j, v i * b j = b j * v i
  aside : ∀ i j, v i * adjoint (b j) = adjoint (b j) * v i
  ticks : ∀ i t x, b i (U₀ t x) = turn (ω i * t) • U₀ t (b i x)
  real : ∀ i, adjoint (r i) = r i
  capped : ∀ i, ‖r i‖ ≤ 1
  inert : ∀ i j, r i * v j = v j * r i
  alien : ∀ i j, i ≠ j → r i * b j = b j * r i
  slow : ∀ i ∈ s, ‖r i * b i - b i * r i‖ ≤ η
  whole : Evolves U₀ U fun _ => pull b v r s

/-- **A question about the strengths.** The operators `q a` sort the states by the strengths of the waves, one operator for each answer `a`.

* `real`, `all`: together they keep the whole state, `∑ a, q a * q a = 1`.
* `still`, `matter`, `strength`: they leave the law without the interaction, the matter and the strengths alone.
* `slow`, `back`: they change little when one quantum is taken out of a wave of `s` or put into it, by at most `κ` in the mean square over the answers. -/
structure Sorts (U₀ : ℝ → V ≃ₗᵢ[ℂ] V) (b v r : ι → V →L[ℂ] V) (s : Finset ι) (q : A → V →L[ℂ] V) (κ : ℝ) : Prop where
  real : ∀ a, adjoint (q a) = q a
  all : ∑ a, q a * q a = 1
  still : ∀ a t x, q a (U₀ t x) = U₀ t (q a x)
  matter : ∀ a i, q a * v i = v i * q a
  strength : ∀ a i, q a * r i = r i * q a
  slow : ∀ i ∈ s, ∀ x, ∑ a, ‖(q a * b i - b i * q a) x‖ ^ 2 ≤ (κ * ‖x‖) ^ 2
  back : ∀ i ∈ s, ∀ x, ∑ a, ‖(q a * adjoint (b i) - adjoint (b i) * q a) x‖ ^ 2 ≤ (κ * ‖x‖) ^ 2

section reversed
variable (h : Strong U₀ U b v r ω η s)
include h

theorem Strong.keeps (i : ι) : adjoint (adjoint (b i)) * adjoint (b i) = 1 := by rw [twice]; exact h.full i

theorem Strong.short (i : ι) : ‖adjoint (b i)‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact h.small i

theorem Strong.puts (i j : ι) : adjoint (b i) * adjoint (b j) = adjoint (b j) * adjoint (b i) := by rw [← reverse, ← reverse, h.others]

theorem Strong.undone (i j : ι) : adjoint (v i) * adjoint (b j) = adjoint (b j) * adjoint (v i) := by rw [← reverse, ← reverse, h.apart]

theorem Strong.fixed (i j : ι) : adjoint (v j) * r i = r i * adjoint (v j) := by
  have := congrArg adjoint (h.inert i j)
  rwa [reverse, reverse, h.real] at this

theorem Strong.foreign (i j : ι) (ij : i ≠ j) : adjoint (b j) * r i = r i * adjoint (b j) := by
  have := congrArg adjoint (h.alien i j ij)
  rwa [reverse, reverse, h.real] at this

theorem Strong.gentle (i : ι) (hi : i ∈ s) : ‖adjoint (b i) * r i - r i * adjoint (b i)‖ ≤ η := by
  have e : adjoint (b i) * r i - r i * adjoint (b i) = adjoint (r i * b i - b i * r i) := by rw [map_sub, reverse, reverse, h.real]
  rw [e, LinearIsometryEquiv.norm_map]
  exact h.slow i hi

theorem Strong.back_ticks (i : ι) (t : ℝ) (x : V) : adjoint (b i) (U₀ t x) = turn (-ω i * t) • U₀ t (adjoint (b i) x) := by
  rw [turned_star (turn_norm _) (h.ticks i t), turn_conj, neg_mul]

theorem Strong.star (i : ι) : adjoint (v i * b i * r i) = adjoint (v i) * r i * adjoint (b i) := by
  rw [reverse, reverse, h.real, ← h.undone i i, ← mul_assoc, ← h.fixed i i]

variable [DecidableEq ι]

/-- **How steps of the reversed hands and the interaction disturb each other.** There are three parts: a quantum is put into an empty wave, and the strength changes over the steps, once for each direction of the exchange. -/
theorem Strong.commutes {s' : Finset ι} (hY : Word (fun i => adjoint (b i)) L s' Y) (x : V) : (Y * pull b v r s - pull b v r s * Y) x = ∑ i ∈ s, (v i ((Y * b i - b i * Y) (r i x)) + v i (b i ((Y * r i - r i * Y) x)) + adjoint (v i) ((Y * r i - r i * Y) (adjoint (b i) x))) := by
  have c1 : ∀ i, v i * Y = Y * v i := fun i => (Anyclocks.word_com (fun k _ => h.aside i k) hY).eq
  have c2 : ∀ i, adjoint (v i) * Y = Y * adjoint (v i) := fun i => (Anyclocks.word_com (fun k _ => h.undone i k) hY).eq
  have c3 : ∀ i, adjoint (b i) * Y = Y * adjoint (b i) := fun i => (Anyclocks.word_com (fun k _ => h.puts i k) hY).eq
  have e : Y * pull b v r s - pull b v r s * Y = ∑ i ∈ s, (v i * ((Y * b i - b i * Y) * r i) + v i * (b i * (Y * r i - r i * Y)) + adjoint (v i) * ((Y * r i - r i * Y) * adjoint (b i))) := by
    rw [pull, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have a : Y * (v i * b i * r i) = v i * (Y * b i * r i) := by
      rw [← mul_assoc, ← mul_assoc, ← c1 i]
      simp only [mul_assoc]
    have a' : Y * (adjoint (v i) * r i * adjoint (b i)) = adjoint (v i) * (Y * r i * adjoint (b i)) := by
      rw [← mul_assoc, ← mul_assoc, ← c2 i]
      simp only [mul_assoc]
    have a'' : adjoint (v i) * r i * adjoint (b i) * Y = adjoint (v i) * (r i * Y * adjoint (b i)) := by
      rw [mul_assoc (adjoint (v i) * r i), c3 i]
      simp only [mul_assoc]
    rw [h.star, mul_add, add_mul, a, a', a'']
    noncomm_ring
  rw [e, ContinuousLinearMap.sum_apply]
  rfl

/-- **The interaction disturbs the steps little.** `ε` bounds the part of the state in which a wave is empty and still acts. For the true strength of light this part is zero. -/
theorem Strong.disturbed {s' : Finset ι} (hY : Word (fun i => adjoint (b i)) (L + 1) s' Y) {x : V} (one : ‖x‖ = 1) {ε : ℝ} (empty : ∀ i ∈ s, ‖r i x - adjoint (b i) (b i (r i x))‖ ≤ ε) : ‖(Y * pull b v r s - pull b v r s * Y) x‖ ≤ (∑ i ∈ s, ‖v i‖) * (ε + 2 * (L * η)) := by
  rw [h.commutes hY, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i hi => ?_
  have g := word_gap (c := fun i => adjoint (b i)) (i := i) (a := b i) h.keeps h.puts (h.full i) (fun k ki => (h.free i k (Ne.symm ki)).symm) hY (r i x)
  have sl := word_slow (c := fun i => adjoint (b i)) (i := i) (r := r i) h.short (h.gentle i hi) (fun k ki => h.foreign i k (Ne.symm ki)) hY
  have t1 : ‖v i ((Y * b i - b i * Y) (r i x))‖ ≤ ‖v i‖ * ε := ((v i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (g.trans (empty i hi)) (norm_nonneg _))
  have t2 : ‖v i (b i ((Y * r i - r i * Y) x))‖ ≤ ‖v i‖ * (L * η) := by
    refine ((v i).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (Anyclocks.below (h.small i) _).trans (((Y * r i - r i * Y).le_opNorm x).trans ?_)
    rw [one, mul_one]
    exact sl
  have t3 : ‖adjoint (v i) ((Y * r i - r i * Y) (adjoint (b i) x))‖ ≤ ‖v i‖ * (L * η) := by
    refine ((adjoint (v i)).le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    refine mul_le_mul_of_nonneg_left (((Y * r i - r i * Y).le_opNorm _).trans ?_) (norm_nonneg _)
    have c1 := Anyclocks.below (h.short i) x
    rw [one] at c1
    exact (mul_le_mul sl c1 (norm_nonneg _) ((norm_nonneg _).trans sl)).trans_eq (mul_one _)
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith

end reversed

section sorts
variable (hq : Sorts U₀ b v r s q κ)
include hq

/-- The answers share out the whole state. -/
theorem Sorts.parts (x : V) : ∑ a, ‖q a x‖ ^ 2 = ‖x‖ ^ 2 := by
  have e : ⟪x, (∑ a, adjoint (q a) * q a) x⟫_ℂ = ⟪x, x⟫_ℂ := by simp only [hq.real, hq.all, ContinuousLinearMap.one_apply]
  simp only [pairs_sum, sq_inner] at e
  exact_mod_cast e

/-- What leaves the question alone shows the same before and after it. -/
theorem Sorts.shown {B : V →L[ℂ] V} (hB : ∀ a, B * q a = q a * B) (y : V) : ∑ a, ⟪q a y, B (q a y)⟫_ℂ = ⟪y, B y⟫_ℂ := by
  have e : ⟪y, (∑ a, adjoint (q a) * (B * q a)) y⟫_ℂ = ⟪y, B y⟫_ℂ := by
    simp only [hq.real, hB, ← mul_assoc, ← Finset.sum_mul, hq.all, one_mul]
  rwa [pairs_sum] at e

/-- **The interaction disturbs the question little.** -/
theorem Sorts.shaken (h : Strong U₀ U b v r ω η s) (k0 : 0 ≤ κ) (x : V) : ∑ a, ‖(q a * pull b v r s - pull b v r s * q a) x‖ ^ 2 ≤ ((∑ i ∈ s, ‖v i‖) * (2 * κ * ‖x‖)) ^ 2 := by
  have q' : ∀ a i, q a * adjoint (v i) = adjoint (v i) * q a := fun a i => by
    have := congrArg adjoint (hq.matter a i)
    rw [reverse, reverse, hq.real] at this
    exact this.symm
  have e : ∀ a, (q a * pull b v r s - pull b v r s * q a) x = ∑ i ∈ s, (v i ((q a * b i - b i * q a) (r i x)) + adjoint (v i) (r i ((q a * adjoint (b i) - adjoint (b i) * q a) x))) := fun a => by
    have e' : q a * pull b v r s - pull b v r s * q a = ∑ i ∈ s, (v i * ((q a * b i - b i * q a) * r i) + adjoint (v i) * (r i * (q a * adjoint (b i) - adjoint (b i) * q a))) := by
      rw [pull, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have a1 : q a * (v i * b i * r i) = v i * (q a * b i * r i) := by
        rw [← mul_assoc, ← mul_assoc, hq.matter a i]
        simp only [mul_assoc]
      have a2 : v i * b i * r i * q a = v i * (b i * q a * r i) := by
        rw [mul_assoc (v i * b i), ← hq.strength a i]
        simp only [mul_assoc]
      have a3 : q a * (adjoint (v i) * r i * adjoint (b i)) = adjoint (v i) * (r i * (q a * adjoint (b i))) := by
        rw [← mul_assoc, ← mul_assoc, q' a i, mul_assoc (adjoint (v i)), hq.strength a i]
        simp only [mul_assoc]
      rw [h.star, mul_add, add_mul, a1, a2, a3]
      noncomm_ring
    rw [e', ContinuousLinearMap.sum_apply]
    rfl
  refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (?_ : _ ≤ ∑ i ∈ s, ‖v i‖ * (‖(q a * b i - b i * q a) (r i x)‖ + ‖(q a * adjoint (b i) - adjoint (b i) * q a) x‖)) 2).trans ?_
  · rw [e]
    refine norm_sum_le_of_le _ fun i _ => (norm_add_le _ _).trans ?_
    rw [mul_add]
    refine add_le_add ((v i).le_opNorm _) (((adjoint (v i)).le_opNorm _).trans ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left (Anyclocks.below (h.capped i) _) (norm_nonneg _)
  · refine minks (a := fun i a => ‖(q a * b i - b i * q a) (r i x)‖ + ‖(q a * adjoint (b i) - adjoint (b i) * q a) x‖) (by positivity) (fun i => norm_nonneg (v i)) (fun i a => by positivity) s fun i hi => ?_
    have rx : ‖r i x‖ ≤ ‖x‖ := Anyclocks.below (h.capped i) x
    have a1 := (hq.slow i hi (r i x)).trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left rx k0) 2)
    exact (mink (mul_nonneg k0 (norm_nonneg x)) (mul_nonneg k0 (norm_nonneg x)) (fun _ => by positivity) (fun _ => le_rfl) a1 (hq.back i hi x)).trans_eq (by ring)

end sorts

/-- **The waves go on evenly, although matter acts on them.** The steps `Y` put quanta into the waves, each wave at most `L` times, and the question `q` is asked afterwards. The law of the whole turns all this as the law without the interaction does, up to the time times the strength `G` of the interaction times `ε + 2 (L η + κ)`. -/
theorem Strong.steady [DecidableEq ι] (h : Strong U₀ U b v r ω η s) (hq : Sorts U₀ b v r s q κ) (k0 : 0 ≤ κ) (n0 : 0 ≤ η) (hY : Word (fun i => adjoint (b i)) (L + 1) s Y) (one : ‖Φ‖ = 1) {ε T : ℝ} (e0 : 0 ≤ ε)
    (empty : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ‖r i (U t Φ) - adjoint (b i) (b i (r i (U t Φ)))‖ ≤ ε) {α : ℝ} (hr : ∀ t x, Y (U₀ t x) = turn (α * t) • U₀ t (Y x)) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    ∑ a, ‖q a (Y (U t Φ)) - turn (α * t) • U t (q a (Y Φ))‖ ^ 2 ≤ (t * ((∑ i ∈ s, ‖v i‖) * (ε + 2 * (L * η + κ)))) ^ 2 := by
  have G0 : 0 ≤ ∑ i ∈ s, ‖v i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  exact drifts (C := fun a => q a * Y) (r := α) (M := fun _ => U) (K := fun _ _ => pull b v r s) h.whole (fun _ => h.whole) (fun a t x => by rw [ContinuousLinearMap.mul_apply, hr, map_smul, hq.still, ContinuousLinearMap.mul_apply]) (fun _ => Φ) (by positivity) t0 fun t' a c => by
    have one' : ‖U t' Φ‖ = 1 := by rw [LinearIsometryEquiv.norm_map, one]
    have m := mink (p := fun a => ‖q a ((Y * pull b v r s - pull b v r s * Y) (U t' Φ))‖) (q := fun a => ‖(q a * pull b v r s - pull b v r s * q a) (Y (U t' Φ))‖) (A := (∑ i ∈ s, ‖v i‖) * (ε + 2 * (L * η))) (B := (∑ i ∈ s, ‖v i‖) * (2 * κ * 1)) (by positivity) (by positivity) (fun a => norm_nonneg ((q a * Y * pull b v r s - pull b v r s * (q a * Y)) (U t' Φ))) (fun a => by
        have e : q a * Y * pull b v r s - pull b v r s * (q a * Y) = q a * (Y * pull b v r s - pull b v r s * Y) + (q a * pull b v r s - pull b v r s * q a) * Y := by noncomm_ring
        rw [e]
        exact norm_add_le _ _) (by
        rw [hq.parts]
        exact pow_le_pow_left₀ (norm_nonneg _) (h.disturbed hY one' (empty t' a (c.trans tT))) 2) (by
        have := hq.shaken h k0 (Y (U t' Φ))
        rwa [same_len (word_whole h.keeps hY), one'] at this)
    exact m.trans_eq (by ring)

/-- What the matter feels if the hands point nearly at the numbers `w i * turn (ω i * t)` and the strengths are nearly the numbers `ρ i`. -/
theorem Strong.felt (h : Strong U₀ U b v r ω η s) (ρ : ι → ℝ) (ρ1 : ∀ i, |ρ i| ≤ 1) (w : ι → ℂ) (w1 : ∀ i, ‖w i‖ = 1) (t : ℝ) (u : V) :
    ‖(pull b v r s - drive v ω s (fun i => ρ i * w i) t) u‖ ≤ ∑ i ∈ s, ‖v i‖ * (2 * ‖r i u - (ρ i : ℂ) • u‖ + (‖b i u - (w i * turn (ω i * t)) • u‖ + ‖adjoint (b i) u - conj (w i * turn (ω i * t)) • u‖)) := by
  have e : (pull b v r s - drive v ω s (fun i => ρ i * w i) t) u = ∑ i ∈ s, (v i (b i (r i u - (ρ i : ℂ) • u) + (ρ i : ℂ) • (b i u - (w i * turn (ω i * t)) • u)) + adjoint (v i) (r i (adjoint (b i) u - conj (w i * turn (ω i * t)) • u) + conj (w i * turn (ω i * t)) • (r i u - (ρ i : ℂ) • u))) := by
    rw [pull, drive, ← Finset.sum_sub_distrib, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.star, map_smulₛₗ]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, map_sub, map_smul, map_add, map_mul, Complex.conj_ofReal]
    module
  rw [e]
  refine norm_sum_le_of_le _ fun i _ => (norm_add_le _ _).trans ?_
  have rr : ‖(ρ i : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact ρ1 i
  have z1 : ‖conj (w i * turn (ω i * t))‖ = 1 := by rw [RCLike.norm_conj, norm_mul, w1, turn_norm, one_mul]
  have a : ‖v i (b i (r i u - (ρ i : ℂ) • u) + (ρ i : ℂ) • (b i u - (w i * turn (ω i * t)) • u))‖ ≤ ‖v i‖ * (‖r i u - (ρ i : ℂ) • u‖ + ‖b i u - (w i * turn (ω i * t)) • u‖) := by
    refine ((v i).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (Anyclocks.below (h.small i) _) ?_)) (norm_nonneg _))
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) rr
  have c : ‖adjoint (v i) (r i (adjoint (b i) u - conj (w i * turn (ω i * t)) • u) + conj (w i * turn (ω i * t)) • (r i u - (ρ i : ℂ) • u))‖ ≤ ‖v i‖ * (‖adjoint (b i) u - conj (w i * turn (ω i * t)) • u‖ + ‖r i u - (ρ i : ℂ) • u‖) := by
    refine ((adjoint (v i)).le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (Anyclocks.below (h.capped i) _) ?_)) (norm_nonneg _)
    rw [norm_smul, z1, one_mul]
  linarith

/-- **The force in a mixture.** If in the mean square the hands are sharp up to `y` and the strengths up to `z`, the matter feels the force of classical waves up to `2 G (y + z)`. -/
theorem Strong.forced (h : Strong U₀ U b v r ω η s) {X : Type*} [Fintype X] (u : X → V) (ρ : X → ι → ℝ) (ρ1 : ∀ x i, |ρ x i| ≤ 1) (w : X → ι → ℂ) (w1 : ∀ x i, ‖w x i‖ = 1) (t : ℝ) {y z : ℝ} (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (back : ∀ i ∈ s, ∑ x, ‖adjoint (b i) (u x) - conj (w x i * turn (ω i * t)) • u x‖ ^ 2 ≤ y ^ 2) (fore : ∀ i ∈ s, ∑ x, ‖b i (u x) - (w x i * turn (ω i * t)) • u x‖ ^ 2 ≤ y ^ 2) (strong : ∀ i ∈ s, ∑ x, ‖r i (u x) - (ρ x i : ℂ) • u x‖ ^ 2 ≤ z ^ 2) :
    ∑ x, ‖(pull b v r s - drive v ω s (fun i => ρ x i * w x i) t) (u x)‖ ^ 2 ≤ (2 * (∑ i ∈ s, ‖v i‖) * (y + z)) ^ 2 := by
  have a : ∀ x, ‖(pull b v r s - drive v ω s (fun i => ρ x i * w x i) t) (u x)‖ ≤ ∑ i ∈ s, ‖v i‖ * (2 * ‖r i (u x) - (ρ x i : ℂ) • u x‖ + (‖b i (u x) - (w x i * turn (ω i * t)) • u x‖ + ‖adjoint (b i) (u x) - conj (w x i * turn (ω i * t)) • u x‖)) := fun x => h.felt (ρ x) (ρ1 x) (w x) (w1 x) t (u x)
  refine (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (a x) 2).trans ?_
  have e : 2 * (∑ i ∈ s, ‖v i‖) * (y + z) = (∑ i ∈ s, ‖v i‖) * (2 * z + (y + y)) := by ring
  rw [e]
  refine minks (a := fun i x => 2 * ‖r i (u x) - (ρ x i : ℂ) • u x‖ + (‖b i (u x) - (w x i * turn (ω i * t)) • u x‖ + ‖adjoint (b i) (u x) - conj (w x i * turn (ω i * t)) • u x‖)) (by positivity) (fun i => norm_nonneg (v i)) (fun i x => by positivity) s fun i hi => ?_
  refine mink (by positivity) (by positivity) (fun _ => by positivity) (fun _ => le_rfl) ?_ (mink y0 y0 (fun _ => by positivity) (fun _ => le_rfl) (fore i hi) (back i hi))
  simp only [mul_pow]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (strong i hi) (by positivity)

/-- `squares` for operators that are given by what they do. -/
theorem squares' {χ : J → V} {Φ : V} {P : (V →L[ℂ] V) → Prop} (seen : ∀ (X X' : V →L[ℂ] V) (z : ℂ) (r : ℝ), (∀ Y, P Y → ‖⟪X (Y Φ), X' (Y Φ)⟫_ℂ - z‖ ≤ r) → ‖∑ j, ⟪X (χ j), X' (χ j)⟫_ℂ - z‖ ≤ r) (X : A → V →L[ℂ] V) {f : A → V → V} (hf : ∀ a u, X a u = f a u) {r : ℝ}
    (h : ∀ Y, P Y → ∑ a, ‖f a (Y Φ)‖ ^ 2 ≤ r) : ∑ j, ∑ a, ‖f a (χ j)‖ ^ 2 ≤ r := by
  simp only [← hf] at h ⊢
  exact squares seen X h

/-- `seen_sum` for operators that are given by what they do. -/
theorem seen_sum' {χ : J → V} {Φ : V} {P : (V →L[ℂ] V) → Prop} (seen : ∀ (X X' : V →L[ℂ] V) (z : ℂ) (r : ℝ), (∀ Y, P Y → ‖⟪X (Y Φ), X' (Y Φ)⟫_ℂ - z‖ ≤ r) → ‖∑ j, ⟪X (χ j), X' (χ j)⟫_ℂ - z‖ ≤ r) (X X' : A → V →L[ℂ] V) {f f' : A → V → V} (hf : ∀ a u, X a u = f a u) (hf' : ∀ a u, X' a u = f' a u) (z : ℂ) (r : ℝ)
    (h : ∀ Y, P Y → ‖∑ a, ⟪f a (Y Φ), f' a (Y Φ)⟫_ℂ - z‖ ≤ r) : ‖∑ j, ∑ a, ⟪f a (χ j), f' a (χ j)⟫_ℂ - z‖ ≤ r := by
  simp only [← hf, ← hf'] at h ⊢
  exact seen_sum seen X X' z r h

/-- The size of the error of `L` equal steps. -/
theorem steps_sq (L : ℕ) : (2 / √(L : ℝ)) ^ 2 = 4 / L := by
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg L)]
  norm_num

/-- **A division of a state by the positions of hands.** `D i` is the reversed hand of the wave `i`. The state `Φ` is divided into finitely many states `χ j`. In each of them the hand points at the number `ζ j i`, up to `β` in the mean square. All together show what `Φ` shows after some steps of the hands, fewer than `L` for each. -/
def Divides [DecidableEq ι] (D : ι → V →L[ℂ] V) (L : ℕ) (s : Finset ι) (Φ : V) (β : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (χ : J → V) (ζ : J → ι → ℂ), (∀ j i, ‖ζ j i‖ = 1) ∧ (∀ i ∈ s, ∑ j, ‖D i (χ j) - ζ j i • χ j‖ ^ 2 ≤ β ^ 2) ∧
    ∀ (X X' : V →L[ℂ] V) (z : ℂ) (r : ℝ), (∀ Y, Word D L s Y → ‖⟪X (Y Φ), X' (Y Φ)⟫_ℂ - z‖ ≤ r) → ‖∑ j, ⟪X (χ j), X' (χ j)⟫_ℂ - z‖ ≤ r

section mixing
variable [DecidableEq ι] (h : Strong U₀ U b v r ω η s) (hq : Sorts U₀ b v r s q κ) (k0 : 0 ≤ κ) (n0 : 0 ≤ η) (one : ‖Φ‖ = 1) {ε T ν : ℝ} (e0 : 0 ≤ ε)
  (empty : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ‖r i (U t Φ) - adjoint (b i) (b i (r i (U t Φ)))‖ ≤ ε) (hν : T * ((∑ i ∈ s, ‖v i‖) * (ε + 2 * (L * η + κ))) ≤ ν)
include h hq k0 n0 one e0 empty hν

/-- `Strong.steady` with one bound `ν` for all times up to `T`. -/
theorem Strong.kept (hY : Word (fun i => adjoint (b i)) (L + 1) s Y) {α : ℝ} (hr : ∀ t x, Y (U₀ t x) = turn (α * t) • U₀ t (Y x)) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) : ∑ a, ‖q a (Y (U t Φ)) - turn (α * t) • U t (q a (Y Φ))‖ ^ 2 ≤ ν ^ 2 := by
  refine (h.steady hq k0 n0 hY one e0 empty hr t0 tT).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  exact (mul_le_mul_of_nonneg_right tT (by positivity)).trans hν

/-- The steps and the question first and the law afterwards: this is nearly the same as the law first, up to a number of length one. -/
theorem Strong.returns (hY : Word (fun i => adjoint (b i)) L s Y) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) : ∃ τ : ℂ, ‖τ‖ = 1 ∧ ∑ a, ‖U t (q a (Y Φ)) - τ • q a (Y (U t Φ))‖ ^ 2 ≤ ν ^ 2 := by
  obtain ⟨α, hr⟩ := word_rate h.back_ticks hY
  have q0 : turn (α * t) ≠ 0 := norm_ne_zero_iff.mp (by rw [turn_norm]; exact one_ne_zero)
  refine ⟨(turn (α * t))⁻¹, by rw [norm_inv, turn_norm, inv_one], (le_of_eq ?_).trans (h.kept hq k0 n0 one e0 empty hν (word_more hY) hr t0 tT)⟩
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : U t (q a (Y Φ)) - (turn (α * t))⁻¹ • q a (Y (U t Φ)) = -((turn (α * t))⁻¹ • (q a (Y (U t Φ)) - turn (α * t) • U t (q a (Y Φ)))) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ q0, one_smul, neg_sub]
  rw [e, norm_neg, norm_smul, norm_inv, turn_norm, inv_one, one_mul]

variable (T0 : 0 ≤ T)
include T0

/-- A reversed hand after the law: it is nearly the law after the reversed hand, turned at the rate of the wave. -/
theorem Strong.stepped (hY : Word (fun i => adjoint (b i)) L s Y) {i : ι} (hi : i ∈ s) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) : ∑ a, ‖adjoint (b i) (U t (q a (Y Φ))) - turn (-ω i * t) • U t (q a (adjoint (b i) (Y Φ)))‖ ^ 2 ≤ (κ + ν + ν) ^ 2 := by
  have ν0 : 0 ≤ ν := le_trans (by positivity) hν
  obtain ⟨α, hr⟩ := word_rate h.back_ticks hY
  have hr' : ∀ t x, (adjoint (b i) * Y) (U₀ t x) = turn ((α + -ω i) * t) • U₀ t ((adjoint (b i) * Y) x) := fun t x => by
    rw [ContinuousLinearMap.mul_apply, hr, map_smul, h.back_ticks, smul_smul, ← turn_add, ContinuousLinearMap.mul_apply]
    congr 2
    ring
  have a := h.kept hq k0 n0 one e0 empty hν (word_more hY) hr t0 tT
  have c := h.kept hq k0 n0 one e0 empty hν (word_step (D := fun i => adjoint (b i)) h.puts hY hi) hr' t0 tT
  have sl := hq.back i hi (Y (U t Φ))
  rw [same_len (word_whole h.keeps hY), LinearIsometryEquiv.norm_map, one, mul_one] at sl
  refine mink3 k0 ν0 ν0 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun a => ?_) sl a c
  have key : turn (α * t) • (adjoint (b i) (U t (q a (Y Φ))) - turn (-ω i * t) • U t (q a (adjoint (b i) (Y Φ)))) = -((q a * adjoint (b i) - adjoint (b i) * q a) (Y (U t Φ))) - adjoint (b i) (q a (Y (U t Φ)) - turn (α * t) • U t (q a (Y Φ))) + (q a ((adjoint (b i) * Y) (U t Φ)) - turn ((α + -ω i) * t) • U t (q a ((adjoint (b i) * Y) Φ))) := by
    rw [add_mul, turn_add]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, map_sub, map_smul]
    module
  have n : ‖adjoint (b i) (U t (q a (Y Φ))) - turn (-ω i * t) • U t (q a (adjoint (b i) (Y Φ)))‖ = ‖turn (α * t) • (adjoint (b i) (U t (q a (Y Φ))) - turn (-ω i * t) • U t (q a (adjoint (b i) (Y Φ))))‖ := by rw [norm_smul, turn_norm, one_mul]
  beta_reduce
  rw [n, key]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_neg _).le (Anyclocks.below (h.short i) _))) le_rfl)

/-- In the histories the reversed hands point at the numbers `ζ j i`, turned at the rates of the waves. -/
theorem Strong.hands_by {χ : J → V} {ζ : J → ι → ℂ} {β : ℝ} (b0 : 0 ≤ β) (seen : ∀ (X X' : V →L[ℂ] V) (z : ℂ) (r : ℝ), (∀ Y, Word (fun i => adjoint (b i)) L s Y → ‖⟪X (Y Φ), X' (Y Φ)⟫_ℂ - z‖ ≤ r) → ‖∑ j, ⟪X (χ j), X' (χ j)⟫_ℂ - z‖ ≤ r) (near : ∀ i ∈ s, ∑ j, ‖adjoint (b i) (χ j) - ζ j i • χ j‖ ^ 2 ≤ β ^ 2) {i : ι} (hi : i ∈ s) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    ∑ x : J × A, ‖adjoint (b i) (U t (q x.2 (χ x.1))) - (ζ x.1 i * turn (-ω i * t)) • U t (q x.2 (χ x.1))‖ ^ 2 ≤ (β + (κ + ν + ν)) ^ 2 := by
  have ν0 : 0 ≤ ν := le_trans (by positivity) hν
  have a : ∑ j, ∑ a, ‖adjoint (b i) (U t (q a (χ j))) - turn (-ω i * t) • U t (q a (adjoint (b i) (χ j)))‖ ^ 2 ≤ (κ + ν + ν) ^ 2 :=
    squares' seen (fun a => adjoint (b i) * (((U t).toContinuousLinearEquiv : V →L[ℂ] V) * q a) - turn (-ω i * t) • (((U t).toContinuousLinearEquiv : V →L[ℂ] V) * (q a * adjoint (b i)))) (fun _ _ => rfl) fun Y hY => h.stepped hq k0 n0 one e0 empty hν T0 hY hi t0 tT
  have c : ∑ j, ∑ a, ‖q a (adjoint (b i) (χ j) - ζ j i • χ j)‖ ^ 2 ≤ β ^ 2 := by
    simp only [hq.parts]
    exact near i hi
  refine mink (p := fun x : J × A => ‖q x.2 (adjoint (b i) (χ x.1) - ζ x.1 i • χ x.1)‖) (q := fun x : J × A => ‖adjoint (b i) (U t (q x.2 (χ x.1))) - turn (-ω i * t) • U t (q x.2 (adjoint (b i) (χ x.1)))‖) (by positivity) (by positivity) (fun _ => norm_nonneg _) (fun x => ?_) ((Fintype.sum_prod_type _).trans_le c) ((Fintype.sum_prod_type _).trans_le a)
  have e : adjoint (b i) (U t (q x.2 (χ x.1))) - (ζ x.1 i * turn (-ω i * t)) • U t (q x.2 (χ x.1)) = turn (-ω i * t) • U t (q x.2 (adjoint (b i) (χ x.1) - ζ x.1 i • χ x.1)) + (adjoint (b i) (U t (q x.2 (χ x.1))) - turn (-ω i * t) • U t (q x.2 (adjoint (b i) (χ x.1)))) := by
    simp only [map_sub, map_smul]
    module
  beta_reduce
  rw [e]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, turn_norm, one_mul, LinearIsometryEquiv.norm_map]

/-- `hands_by` for a division with `L` equal steps. -/
theorem Strong.hands {χ : J → V} {ζ : J → ι → ℂ} (hL : L ≠ 0) (seen : ∀ (X X' : V →L[ℂ] V) (z : ℂ) (r : ℝ), (∀ Y, Word (fun i => adjoint (b i)) L s Y → ‖⟪X (Y Φ), X' (Y Φ)⟫_ℂ - z‖ ≤ r) → ‖∑ j, ⟪X (χ j), X' (χ j)⟫_ℂ - z‖ ≤ r) (near : ∀ i ∈ s, ∑ j, ‖adjoint (b i) (χ j) - ζ j i • χ j‖ ^ 2 ≤ 4 / L) {i : ι} (hi : i ∈ s) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    ∑ x : J × A, ‖adjoint (b i) (U t (q x.2 (χ x.1))) - (ζ x.1 i * turn (-ω i * t)) • U t (q x.2 (χ x.1))‖ ^ 2 ≤ (2 / √L + (κ + ν + ν)) ^ 2 :=
  h.hands_by hq k0 n0 one e0 empty hν T0 (by positivity) seen (fun i hi => (near i hi).trans_eq (steps_sq L).symm) hi t0 tT

/-- In the histories the strengths are the numbers `ρ a i`. -/
theorem Strong.strengths {χ : J → V} {ρ : A → ι → ℝ} (ρ1 : ∀ a i, |ρ a i| ≤ 1) {σ : ℝ} (s0 : 0 ≤ σ) (sharp : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ∀ Y, Word (fun i => adjoint (b i)) L s Y → ∑ a, ‖r i (q a (Y (U t Φ))) - (ρ a i : ℂ) • q a (Y (U t Φ))‖ ^ 2 ≤ σ ^ 2)
    (seen : ∀ (X X' : V →L[ℂ] V) (z : ℂ) (r : ℝ), (∀ Y, Word (fun i => adjoint (b i)) L s Y → ‖⟪X (Y Φ), X' (Y Φ)⟫_ℂ - z‖ ≤ r) → ‖∑ j, ⟪X (χ j), X' (χ j)⟫_ℂ - z‖ ≤ r) {i : ι} (hi : i ∈ s) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) : ∑ x : J × A, ‖r i (U t (q x.2 (χ x.1))) - (ρ x.2 i : ℂ) • U t (q x.2 (χ x.1))‖ ^ 2 ≤ (2 * ν + σ) ^ 2 := by
  have ν0 : 0 ≤ ν := le_trans (by positivity) hν
  refine (Fintype.sum_prod_type _).trans_le ?_
  refine squares' seen (fun a => (r i - (ρ a i : ℂ) • (1 : V →L[ℂ] V)) * (((U t).toContinuousLinearEquiv : V →L[ℂ] V) * q a)) (f := fun a u => r i (U t (q a u)) - (ρ a i : ℂ) • U t (q a u)) (fun _ _ => rfl) fun Y hY => ?_
  obtain ⟨τ, τ1, hτ⟩ := h.returns hq k0 n0 one e0 empty hν hY t0 tT
  refine mink (p := fun a => 2 * ‖U t (q a (Y Φ)) - τ • q a (Y (U t Φ))‖) (q := fun a => ‖r i (q a (Y (U t Φ))) - (ρ a i : ℂ) • q a (Y (U t Φ))‖) (by positivity) s0 (fun _ => norm_nonneg _) (fun a => ?_) ?_ (sharp t t0 tT i hi Y hY)
  · have e : r i (U t (q a (Y Φ))) - (ρ a i : ℂ) • U t (q a (Y Φ)) = (r i (U t (q a (Y Φ)) - τ • q a (Y (U t Φ))) - (ρ a i : ℂ) • (U t (q a (Y Φ)) - τ • q a (Y (U t Φ)))) + τ • (r i (q a (Y (U t Φ))) - (ρ a i : ℂ) • q a (Y (U t Φ))) := by
      simp only [map_sub, map_smul]
      module
    beta_reduce
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) (by rw [norm_smul, τ1, one_mul]))
    have a1 := Anyclocks.below (h.capped i) (U t (q a (Y Φ)) - τ • q a (Y (U t Φ)))
    have a2 : ‖(ρ a i : ℂ) • (U t (q a (Y Φ)) - τ • q a (Y (U t Φ)))‖ ≤ ‖U t (q a (Y Φ)) - τ • q a (Y (U t Φ))‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (ρ1 a i)
    linarith
  · simp only [mul_pow]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hτ (by positivity)

/-- The histories together show what the state shows, for everything that leaves the reversed hands and the question alone. -/
theorem Strong.shows {χ : J → V} (seen : ∀ (X X' : V →L[ℂ] V) (z : ℂ) (r : ℝ), (∀ Y, Word (fun i => adjoint (b i)) L s Y → ‖⟪X (Y Φ), X' (Y Φ)⟫_ℂ - z‖ ≤ r) → ‖∑ j, ⟪X (χ j), X' (χ j)⟫_ℂ - z‖ ≤ r) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) {B : V →L[ℂ] V} (hB : ∀ i ∈ s, B * adjoint (b i) = adjoint (b i) * B) (hBq : ∀ a, B * q a = q a * B) :
    ‖∑ x : J × A, ⟪U t (q x.2 (χ x.1)), B (U t (q x.2 (χ x.1)))⟫_ℂ - ⟪U t Φ, B (U t Φ)⟫_ℂ‖ ≤ 2 * ν * ‖B‖ := by
  have ν0 : 0 ≤ ν := le_trans (by positivity) hν
  rw [Fintype.sum_prod_type]
  refine seen_sum' seen (fun a => ((U t).toContinuousLinearEquiv : V →L[ℂ] V) * q a) (fun a => B * (((U t).toContinuousLinearEquiv : V →L[ℂ] V) * q a)) (f := fun a u => U t (q a u)) (f' := fun a u => B (U t (q a u))) (fun _ _ => rfl) (fun _ _ => rfl) _ _ fun Y hY => ?_
  obtain ⟨τ, τ1, hτ⟩ := h.returns hq k0 n0 one e0 empty hν hY t0 tT
  have len := same_len (word_whole h.keeps hY)
  have n1 : ∑ a, ‖U t (q a (Y Φ))‖ ^ 2 ≤ 1 := by
    simp only [LinearIsometryEquiv.norm_map]
    rw [hq.parts, len, one, one_pow]
  have n2 : ∑ a, ‖τ • q a (Y (U t Φ))‖ ^ 2 ≤ 1 := by
    simp only [norm_smul, τ1, one_mul]
    rw [hq.parts, len, LinearIsometryEquiv.norm_map, one, one_pow]
  have ns := near_sum B ν0 n1 n2 hτ
  have tt : conj τ * τ = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, τ1]; simp
  have each : ∀ a, ⟪τ • q a (Y (U t Φ)), B (τ • q a (Y (U t Φ)))⟫_ℂ = ⟪q a (Y (U t Φ)), B (q a (Y (U t Φ)))⟫_ℂ := fun a => by
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, tt, one_mul]
  have c : B (Y (U t Φ)) = Y (B (U t Φ)) := by rw [← ContinuousLinearMap.mul_apply, (Anyclocks.word_com hB hY).eq, ContinuousLinearMap.mul_apply]
  simp only [each] at ns
  rw [hq.shown hBq, c, iso_inner (word_whole h.keeps hY)] at ns
  exact ns

end mixing

/-- With `L` equal steps the hands are sharp up to `2 / √L`. -/
theorem Strong.divides [DecidableEq ι] (h : Strong U₀ U b v r ω η s) (one : ‖Φ‖ = 1) (hL : L ≠ 0) : Divides (fun i => adjoint (b i)) L s Φ (2 / √L) := by
  obtain ⟨J, i, χ, ζ, ζ1, -, -, near, seen⟩ := compared (p := fun _ => (1 : V →L[ℂ] V)) (q := fun i => adjoint (b i)) (fun i => Anyclocks.single (h.short i)) (fun i j => by rw [Anyclocks.alone, Anyclocks.alone]; exact h.puts i j) hL Φ s
  simp only [Anyclocks.alone] at near seen
  simp only [one, one_pow, mul_one] at near
  exact ⟨J, i, χ, ζ, ζ1, fun i hi => (near i hi).trans_eq (steps_sq L).symm, seen⟩

/-- **Matter in light with a strength, for any state.** Matter and waves act on each other with the energy `pull b v r s`, which does not depend on time. The law of the whole is `U`. Take any state `Φ`, a number `L` of steps, and a question `q` about the strengths with the answers `a`. Then `Φ` is a mixture of finitely many histories `χ (j, a)`, all moved by the law of the whole. Their chances add up to one.

* In the history `(j, a)` the hand of the wave `i` points at `w j i` at the time `0`, and it goes on at its own rate as if there were no matter.
* In the history `(j, a)` the strength of the wave `i` is the number `ρ a i`.
* At every time the mixture shows what the state shows at this time, for everything that leaves the reversed hands and the question alone. This includes everything about the matter.
* In the history `(j, a)` the matter follows a law that depends on time: the one with the energy `drive v ω s (fun i => ρ a i * w j i)`. This is the force of a classical wave with the strength `ρ a i` and the position `w j i`.

What is asked of the state, at every time up to `T`:

* `empty`: the part in which a wave is empty and still acts is at most `ε`.
* `sharp`: after the question, and after any steps `Y` of the reversed hands, the strength of the wave `i` is `ρ a i` up to `σ`, in the mean square over the answers.

The errors are in the mean square over the histories. `G` is the strength of the interaction, at least the sum of all `‖v i‖`. The error `ν = T G (ε + 2 (L η + κ))` comes from the interaction: `L η` is the change of a strength over `L` steps, and `κ` is the change of the question over one step. The hands are sharp up to `y = 2 / √L + κ + 2 ν` and the strengths up to `z = σ + 2 ν`. -/
theorem Strong.mixed_by [DecidableEq ι] (h : Strong U₀ U b v r ω η s) (hq : Sorts U₀ b v r s q κ) (k0 : 0 ≤ κ) (n0 : 0 ≤ η) (one : ‖Φ‖ = 1) {β : ℝ} (b0 : 0 ≤ β) (hd : Divides (fun i => adjoint (b i)) L s Φ β) {ε T : ℝ} (e0 : 0 ≤ ε) (T0 : 0 ≤ T)
    (empty : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ‖r i (U t Φ) - adjoint (b i) (b i (r i (U t Φ)))‖ ≤ ε) {ρ : A → ι → ℝ} (ρ1 : ∀ a i, |ρ a i| ≤ 1) {σ : ℝ} (s0 : 0 ≤ σ)
    (sharp : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ∀ Y, Word (fun i => adjoint (b i)) L s Y → ∑ a, ‖r i (q a (Y (U t Φ))) - (ρ a i : ℂ) • q a (Y (U t Φ))‖ ^ 2 ≤ σ ^ 2)
    {G ν y z : ℝ} (hG : ∑ i ∈ s, ‖v i‖ ≤ G) (hν : ν = T * (G * (ε + 2 * (L * η + κ)))) (hy : y = β + κ + 2 * ν) (hz : z = σ + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J × A → V) (w : J → ι → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ ∑ x, ‖χ x‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ i ∈ s, ∑ x, ‖adjoint (b i) (U t (χ x)) - conj (w x.1 i * turn (ω i * t)) • U t (χ x)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ i ∈ s, ∑ x, ‖b i (U t (χ x)) - (w x.1 i * turn (ω i * t)) • U t (χ x)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ i ∈ s, ∑ x, ‖r i (U t (χ x)) - (ρ x.2 i : ℂ) • U t (χ x)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : V →L[ℂ] V, (∀ i ∈ s, B * adjoint (b i) = adjoint (b i) * B) → (∀ a, B * q a = q a * B) → ‖∑ x, ⟪U t (χ x), B (U t (χ x))⟫_ℂ - ⟪U t Φ, B (U t Φ)⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      (∑ x, ‖(pull b v r s - drive v ω s (fun i => ρ x.2 i * w x.1 i) t) (U t (χ x))‖ ^ 2 ≤ (2 * G * (y + z)) ^ 2) ∧
      ∀ M : J × A → ℝ → V ≃ₗᵢ[ℂ] V, (∀ x, Evolves U₀ (M x) (drive v ω s fun i => ρ x.2 i * w x.1 i)) → ∑ x, ‖U t (χ x) - M x t (χ x)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 := by
  have G0 : 0 ≤ G := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hG
  have ν0 : 0 ≤ ν := by rw [hν]; positivity
  have hν' : T * ((∑ i ∈ s, ‖v i‖) * (ε + 2 * (L * η + κ))) ≤ ν := by
    rw [hν]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG (by positivity)) T0
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have ey : β + (κ + ν + ν) = y := by rw [hy]; ring
  have ez : 2 * ν + σ = z := by rw [hz]; ring
  obtain ⟨J, _, χ, ζ, ζ1, near, seen⟩ := hd
  have w1 : ∀ j i, ‖conj (ζ j i)‖ = 1 := fun j i => by rw [RCLike.norm_conj, ζ1]
  have cw : ∀ j i t, conj (conj (ζ j i) * turn (ω i * t)) = ζ j i * turn (-ω i * t) := fun j i t => by
    rw [map_mul, Complex.conj_conj, turn_conj, neg_mul]
  have unit : ∀ j i t, ‖conj (ζ j i) * turn (ω i * t)‖ = 1 := fun j i t => by rw [norm_mul, w1, turn_norm, one_mul]
  have hands : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ∑ x : J × A, ‖adjoint (b i) (U t (q x.2 (χ x.1))) - conj (conj (ζ x.1 i) * turn (ω i * t)) • U t (q x.2 (χ x.1))‖ ^ 2 ≤ y ^ 2 := fun t t0 tT i hi => by
    have a := h.hands_by hq k0 n0 one e0 empty hν' T0 b0 seen near hi t0 tT
    rw [ey] at a
    simpa only [cw] using a
  have fore : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ∑ x : J × A, ‖b i (U t (q x.2 (χ x.1))) - (conj (ζ x.1 i) * turn (ω i * t)) • U t (q x.2 (χ x.1))‖ ^ 2 ≤ y ^ 2 := fun t t0 tT i hi =>
    (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (forth (h.full i) (h.small i) _ (unit x.1 i t)) 2).trans (hands t t0 tT i hi)
  have strong : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ∑ x : J × A, ‖r i (U t (q x.2 (χ x.1))) - (ρ x.2 i : ℂ) • U t (q x.2 (χ x.1))‖ ^ 2 ≤ z ^ 2 := fun t t0 tT i hi => by
    have a := h.strengths hq k0 n0 one e0 empty hν' T0 ρ1 s0 sharp seen hi t0 tT
    rwa [ez] at a
  have force : ∀ t, 0 ≤ t → t ≤ T → ∑ x : J × A, ‖(pull b v r s - drive v ω s (fun i => ρ x.2 i * conj (ζ x.1 i)) t) (U t (q x.2 (χ x.1)))‖ ^ 2 ≤ (2 * G * (y + z)) ^ 2 := fun t t0 tT =>
    (h.forced (fun x : J × A => U t (q x.2 (χ x.1))) (fun x => ρ x.2) (fun x => ρ1 x.2) (fun x i => conj (ζ x.1 i)) (fun x => w1 x.1) t y0 z0 (hands t t0 tT) (fore t t0 tT) (strong t t0 tT)).trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG zero_le_two) (add_nonneg y0 z0)) 2)
  have tot : ∑ x : J × A, ‖q x.2 (χ x.1)‖ ^ 2 = 1 := by
    have a := seen 1 1 1 0 fun Y hY => by
      rw [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, same_len (word_whole h.keeps hY), one]
      simp
    have e : ∑ j, ⟪(1 : V →L[ℂ] V) (χ j), (1 : V →L[ℂ] V) (χ j)⟫_ℂ = ((∑ j, ‖χ j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K]
      rfl
    rw [e] at a
    have tot : ∑ j, ‖χ j‖ ^ 2 = 1 := by exact_mod_cast sub_eq_zero.mp (norm_le_zero_iff.mp a)
    rw [Fintype.sum_prod_type]
    simp only [hq.parts]
    exact tot
  refine ⟨J, inferInstance, fun x => q x.2 (χ x.1), fun j i => conj (ζ j i), w1, tot, fun t t0 tT => ⟨hands t t0 tT, fore t t0 tT, strong t t0 tT, fun B hB hBq => h.shows hq k0 n0 one e0 empty hν' T0 seen t0 tT hB hBq, force t t0 tT, fun M hM => ?_⟩⟩
  have d := drift (C := 1) (r := 0) h.whole hM (fun t x => by rw [zero_mul]; simp [turn]) (fun x : J × A => q x.2 (χ x.1)) (k := 2 * G * (y + z)) (by positivity) t0 fun t' a c => by
    simp only [one_mul, mul_one]
    exact force t' a (c.trans tT)
  simpa [turn] using d

/-- `mixed_by` for a division with `L` equal steps, which is sharp up to `β = 2 / √L`. -/
theorem Strong.mixed [DecidableEq ι] (h : Strong U₀ U b v r ω η s) (hq : Sorts U₀ b v r s q κ) (k0 : 0 ≤ κ) (n0 : 0 ≤ η) (one : ‖Φ‖ = 1) (hL : L ≠ 0) {ε T : ℝ} (e0 : 0 ≤ ε) (T0 : 0 ≤ T)
    (empty : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ‖r i (U t Φ) - adjoint (b i) (b i (r i (U t Φ)))‖ ≤ ε) {ρ : A → ι → ℝ} (ρ1 : ∀ a i, |ρ a i| ≤ 1) {σ : ℝ} (s0 : 0 ≤ σ)
    (sharp : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ∀ Y, Word (fun i => adjoint (b i)) L s Y → ∑ a, ‖r i (q a (Y (U t Φ))) - (ρ a i : ℂ) • q a (Y (U t Φ))‖ ^ 2 ≤ σ ^ 2)
    {G ν y z : ℝ} (hG : ∑ i ∈ s, ‖v i‖ ≤ G) (hν : ν = T * (G * (ε + 2 * (L * η + κ)))) (hy : y = 2 / √L + κ + 2 * ν) (hz : z = σ + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J × A → V) (w : J → ι → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ ∑ x, ‖χ x‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ i ∈ s, ∑ x, ‖adjoint (b i) (U t (χ x)) - conj (w x.1 i * turn (ω i * t)) • U t (χ x)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ i ∈ s, ∑ x, ‖b i (U t (χ x)) - (w x.1 i * turn (ω i * t)) • U t (χ x)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ i ∈ s, ∑ x, ‖r i (U t (χ x)) - (ρ x.2 i : ℂ) • U t (χ x)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : V →L[ℂ] V, (∀ i ∈ s, B * adjoint (b i) = adjoint (b i) * B) → (∀ a, B * q a = q a * B) → ‖∑ x, ⟪U t (χ x), B (U t (χ x))⟫_ℂ - ⟪U t Φ, B (U t Φ)⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      (∑ x, ‖(pull b v r s - drive v ω s (fun i => ρ x.2 i * w x.1 i) t) (U t (χ x))‖ ^ 2 ≤ (2 * G * (y + z)) ^ 2) ∧
      ∀ M : J × A → ℝ → V ≃ₗᵢ[ℂ] V, (∀ x, Evolves U₀ (M x) (drive v ω s fun i => ρ x.2 i * w x.1 i)) → ∑ x, ‖U t (χ x) - M x t (χ x)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 :=
  h.mixed_by hq k0 n0 one (by positivity) (h.divides one hL) e0 T0 empty ρ1 s0 sharp hG hν hy hz

/-- `Strong.mixed` for a state `Φ` that the law of the whole only multiplies by a number. The two conditions are now conditions on `Φ` alone, and the mixture shows at every time what `Φ` shows. -/
theorem Strong.unchanging_by [DecidableEq ι] (h : Strong U₀ U b v r ω η s) (hq : Sorts U₀ b v r s q κ) (k0 : 0 ≤ κ) (n0 : 0 ≤ η) (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) {β : ℝ} (b0 : 0 ≤ β) (hd : Divides (fun i => adjoint (b i)) L s Φ β) {ε T : ℝ} (e0 : 0 ≤ ε) (T0 : 0 ≤ T)
    (empty : ∀ i ∈ s, ‖r i Φ - adjoint (b i) (b i (r i Φ))‖ ≤ ε) {ρ : A → ι → ℝ} (ρ1 : ∀ a i, |ρ a i| ≤ 1) {σ : ℝ} (s0 : 0 ≤ σ)
    (sharp : ∀ i ∈ s, ∀ Y, Word (fun i => adjoint (b i)) L s Y → ∑ a, ‖r i (q a (Y Φ)) - (ρ a i : ℂ) • q a (Y Φ)‖ ^ 2 ≤ σ ^ 2)
    {G ν y z : ℝ} (hG : ∑ i ∈ s, ‖v i‖ ≤ G) (hν : ν = T * (G * (ε + 2 * (L * η + κ)))) (hy : y = β + κ + 2 * ν) (hz : z = σ + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J × A → V) (w : J → ι → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ ∑ x, ‖χ x‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ i ∈ s, ∑ x, ‖b i (U t (χ x)) - (w x.1 i * turn (ω i * t)) • U t (χ x)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ i ∈ s, ∑ x, ‖r i (U t (χ x)) - (ρ x.2 i : ℂ) • U t (χ x)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : V →L[ℂ] V, (∀ i ∈ s, B * adjoint (b i) = adjoint (b i) * B) → (∀ a, B * q a = q a * B) → ‖∑ x, ⟪U t (χ x), B (U t (χ x))⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ M : J × A → ℝ → V ≃ₗᵢ[ℂ] V, (∀ x, Evolves U₀ (M x) (drive v ω s fun i => ρ x.2 i * w x.1 i)) → ∑ x, ‖U t (χ x) - M x t (χ x)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 := by
  have p1 : ∀ (t : ℝ) (p : ℂ), U t Φ = p • Φ → ‖p‖ = 1 := fun t p hp => by
    have := congrArg norm hp
    rwa [LinearIsometryEquiv.norm_map, norm_smul, one, mul_one, eq_comm] at this
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := h.mixed_by hq k0 n0 one b0 hd e0 T0 (fun t _ _ i hi => by
    obtain ⟨p, hp⟩ := rest t
    rw [hp, map_smul, map_smul, map_smul, ← smul_sub, norm_smul, p1 t p hp, one_mul]
    exact empty i hi) ρ1 s0 (fun t _ _ i hi Y hY => by
    obtain ⟨p, hp⟩ := rest t
    have e : ∀ a, r i (q a (Y (U t Φ))) - (ρ a i : ℂ) • q a (Y (U t Φ)) = p • (r i (q a (Y Φ)) - (ρ a i : ℂ) • q a (Y Φ)) := fun a => by
      rw [hp]
      simp only [map_smul]
      module
    simp only [e, norm_smul, p1 t p hp, one_mul]
    exact sharp i hi Y hY) hG hν hy hz
  refine ⟨J, i, χ, w, w1, sum, fun t t0 tT => ?_⟩
  obtain ⟨-, a, c, d, -, e⟩ := all t t0 tT
  refine ⟨a, c, fun B hB hBq => ?_, e⟩
  obtain ⟨p, hp⟩ := rest t
  have e : ⟪U t Φ, B (U t Φ)⟫_ℂ = ⟪Φ, B Φ⟫_ℂ := by
    rw [hp, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, p1 t p hp]
    simp
  rw [← e]
  exact d B hB hBq

/-- `unchanging_by` for a division with `L` equal steps, which is sharp up to `β = 2 / √L`. -/
theorem Strong.unchanging [DecidableEq ι] (h : Strong U₀ U b v r ω η s) (hq : Sorts U₀ b v r s q κ) (k0 : 0 ≤ κ) (n0 : 0 ≤ η) (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (hL : L ≠ 0) {ε T : ℝ} (e0 : 0 ≤ ε) (T0 : 0 ≤ T)
    (empty : ∀ i ∈ s, ‖r i Φ - adjoint (b i) (b i (r i Φ))‖ ≤ ε) {ρ : A → ι → ℝ} (ρ1 : ∀ a i, |ρ a i| ≤ 1) {σ : ℝ} (s0 : 0 ≤ σ)
    (sharp : ∀ i ∈ s, ∀ Y, Word (fun i => adjoint (b i)) L s Y → ∑ a, ‖r i (q a (Y Φ)) - (ρ a i : ℂ) • q a (Y Φ)‖ ^ 2 ≤ σ ^ 2)
    {G ν y z : ℝ} (hG : ∑ i ∈ s, ‖v i‖ ≤ G) (hν : ν = T * (G * (ε + 2 * (L * η + κ)))) (hy : y = 2 / √L + κ + 2 * ν) (hz : z = σ + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J × A → V) (w : J → ι → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ ∑ x, ‖χ x‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ i ∈ s, ∑ x, ‖b i (U t (χ x)) - (w x.1 i * turn (ω i * t)) • U t (χ x)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ i ∈ s, ∑ x, ‖r i (U t (χ x)) - (ρ x.2 i : ℂ) • U t (χ x)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : V →L[ℂ] V, (∀ i ∈ s, B * adjoint (b i) = adjoint (b i) * B) → (∀ a, B * q a = q a * B) → ‖∑ x, ⟪U t (χ x), B (U t (χ x))⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ M : J × A → ℝ → V ≃ₗᵢ[ℂ] V, (∀ x, Evolves U₀ (M x) (drive v ω s fun i => ρ x.2 i * w x.1 i)) → ∑ x, ‖U t (χ x) - M x t (χ x)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 :=
  h.unchanging_by hq k0 n0 one rest (by positivity) (h.divides one hL) e0 T0 empty ρ1 s0 sharp hG hν hy hz

/-- **Matter in true light, for a state that never changes.** Matter and waves act on each other with the energy `pull b v r s`: the matter takes and gives quanta as strongly as the strengths `r i` of the waves say. This energy does not depend on time. The law `U` of the whole only multiplies the state `Φ` by a number. So nothing happens in `Φ`.

A question `q` sorts the states by the strengths of the waves: where the answer is `a`, the strength of the wave `i` is the number `ρ a i` up to `σ` (`window`). Then `Φ` is a mixture of finitely many histories `χ (j, a)`, all moved by the law of the whole. Their chances add up to one. At every time `t` up to `T`:

* In the history `(j, a)` the hand of the wave `i` points at `w j i`, turned at the rate `ω i` of the wave. So the wave moves.
* In the history `(j, a)` the strength of the wave `i` is `ρ a i`.
* The mixture shows what `Φ` shows, for everything that leaves the reversed hands and the question alone. This includes everything about the matter.
* In the history `(j, a)` the matter follows a law that depends on time. Its energy is `drive v ω s (fun i => ρ a i * w j i)`: the force of a classical wave with the strength `ρ a i` and the position `w j i`.

The errors are in the mean square over the histories. `G` is at least the sum of all `‖v i‖`. `ε` bounds the part of `Φ` in which a wave is empty and still acts; for true light it is zero. `η` is the change of a strength by one quantum and `κ` the change of the question by one quantum. With `ν = T G (ε + 2 (L η + κ))`, the hands are sharp up to `y = 2 / √L + κ + 2 ν`, the strengths up to `z = σ + 2 ν`, and the matter follows its law up to `t · 2 G (y + z)`. -/
theorem Strong.matter_by [DecidableEq ι] (h : Strong U₀ U b v r ω η s) (hq : Sorts U₀ b v r s q κ) (k0 : 0 ≤ κ) (n0 : 0 ≤ η) (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) {β : ℝ} (b0 : 0 ≤ β) (hd : Divides (fun i => adjoint (b i)) L s Φ β) {ε T : ℝ} (e0 : 0 ≤ ε) (T0 : 0 ≤ T)
    (empty : ∀ i ∈ s, ‖r i Φ - adjoint (b i) (b i (r i Φ))‖ ≤ ε) {ρ : A → ι → ℝ} (ρ1 : ∀ a i, |ρ a i| ≤ 1) {σ : ℝ} (s0 : 0 ≤ σ) (window : ∀ a, ∀ i ∈ s, ∀ x, ‖r i (q a x) - (ρ a i : ℂ) • q a x‖ ≤ σ * ‖q a x‖)
    {G ν y z : ℝ} (hG : ∑ i ∈ s, ‖v i‖ ≤ G) (hν : ν = T * (G * (ε + 2 * (L * η + κ)))) (hy : y = β + κ + 2 * ν) (hz : z = σ + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J × A → V) (w : J → ι → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ ∑ x, ‖χ x‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ i ∈ s, ∑ x, ‖b i (U t (χ x)) - (w x.1 i * turn (ω i * t)) • U t (χ x)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ i ∈ s, ∑ x, ‖r i (U t (χ x)) - (ρ x.2 i : ℂ) • U t (χ x)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : V →L[ℂ] V, (∀ i ∈ s, B * adjoint (b i) = adjoint (b i) * B) → (∀ a, B * q a = q a * B) → ‖∑ x, ⟪U t (χ x), B (U t (χ x))⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ M : J × A → ℝ → V ≃ₗᵢ[ℂ] V, (∀ x, Evolves U₀ (M x) (drive v ω s fun i => ρ x.2 i * w x.1 i)) → ∑ x, ‖U t (χ x) - M x t (χ x)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 :=
  h.unchanging_by hq k0 n0 one rest b0 hd e0 T0 empty ρ1 s0 (fun i hi Y hY => by
    refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (window a i hi (Y Φ)) 2).trans_eq ?_
    simp only [mul_pow]
    rw [← Finset.mul_sum, hq.parts, same_len (word_whole h.keeps hY), one, one_pow, mul_one]) hG hν hy hz

/-- `matter_by` for a division with `L` equal steps, which is sharp up to `β = 2 / √L`. -/
theorem Strong.matter [DecidableEq ι] (h : Strong U₀ U b v r ω η s) (hq : Sorts U₀ b v r s q κ) (k0 : 0 ≤ κ) (n0 : 0 ≤ η) (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (hL : L ≠ 0) {ε T : ℝ} (e0 : 0 ≤ ε) (T0 : 0 ≤ T)
    (empty : ∀ i ∈ s, ‖r i Φ - adjoint (b i) (b i (r i Φ))‖ ≤ ε) {ρ : A → ι → ℝ} (ρ1 : ∀ a i, |ρ a i| ≤ 1) {σ : ℝ} (s0 : 0 ≤ σ) (window : ∀ a, ∀ i ∈ s, ∀ x, ‖r i (q a x) - (ρ a i : ℂ) • q a x‖ ≤ σ * ‖q a x‖)
    {G ν y z : ℝ} (hG : ∑ i ∈ s, ‖v i‖ ≤ G) (hν : ν = T * (G * (ε + 2 * (L * η + κ)))) (hy : y = 2 / √L + κ + 2 * ν) (hz : z = σ + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J × A → V) (w : J → ι → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ ∑ x, ‖χ x‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ i ∈ s, ∑ x, ‖b i (U t (χ x)) - (w x.1 i * turn (ω i * t)) • U t (χ x)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ i ∈ s, ∑ x, ‖r i (U t (χ x)) - (ρ x.2 i : ℂ) • U t (χ x)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : V →L[ℂ] V, (∀ i ∈ s, B * adjoint (b i) = adjoint (b i) * B) → (∀ a, B * q a = q a * B) → ‖∑ x, ⟪U t (χ x), B (U t (χ x))⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ M : J × A → ℝ → V ≃ₗᵢ[ℂ] V, (∀ x, Evolves U₀ (M x) (drive v ω s fun i => ρ x.2 i * w x.1 i)) → ∑ x, ‖U t (χ x) - M x t (χ x)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 :=
  h.matter_by hq k0 n0 one rest (by positivity) (h.divides one hL) e0 T0 empty ρ1 s0 window hG hν hy hz

/-- The question that asks nothing. -/
theorem sorts_one (U₀ : ℝ → V ≃ₗᵢ[ℂ] V) (b v r : ι → V →L[ℂ] V) (s : Finset ι) : Sorts U₀ b v r s (fun _ : Unit => (1 : V →L[ℂ] V)) 0 where
  real := fun _ => star_one _
  all := by simp
  still := fun _ _ _ => rfl
  matter := fun _ _ => by rw [one_mul, mul_one]
  strength := fun _ _ => by rw [one_mul, mul_one]
  slow := fun _ _ _ => by simp
  back := fun _ _ _ => by simp

omit [CompleteSpace V] in
theorem unit_sum {M : Type*} [AddCommMonoid M] (f : J × Unit → M) : ∑ x, f x = ∑ j, f (j, ()) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => Fintype.sum_unique _

/-- **Matter in true light, if the strengths are sharp.** This is `Strong.matter` without a question. It is for a state `Φ` that never changes and in which the strength of each wave `i` is already a number `ρ i`, up to `δ`. For example a wave that holds about `N` quanta, with a spread that is small against `N`.

Then `Φ` is a mixture of finitely many histories `χ j`. In the history `j` the hand of the wave `i` points at `w j i` and turns at the rate of the wave, the strength stays `ρ i`, and the matter follows the law with the energy `drive v ω s (fun i => ρ i * w j i)`. This is the usual law of matter in a classical wave with the amplitude `ρ i * w j i`. The mixture shows at every time what `Φ` shows.

With `ν = T G (ε + 2 L η)`, the hands are sharp up to `y = 2 / √L + 2 ν`, the strengths up to `z = δ + L η + 2 ν`, and the matter follows its law up to `t · 2 G (y + z)`. -/
theorem Strong.sharp [DecidableEq ι] (h : Strong U₀ U b v r ω η s) (n0 : 0 ≤ η) (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (hL : L ≠ 0) {ε T : ℝ} (e0 : 0 ≤ ε) (T0 : 0 ≤ T)
    (empty : ∀ i ∈ s, ‖r i Φ - adjoint (b i) (b i (r i Φ))‖ ≤ ε) {ρ : ι → ℝ} (ρ1 : ∀ i, |ρ i| ≤ 1) {δ : ℝ} (d0 : 0 ≤ δ) (near : ∀ i ∈ s, ‖r i Φ - (ρ i : ℂ) • Φ‖ ≤ δ)
    {G ν y z : ℝ} (hG : ∑ i ∈ s, ‖v i‖ ≤ G) (hν : ν = T * (G * (ε + 2 * (L * η)))) (hy : y = 2 / √L + 2 * ν) (hz : z = δ + L * η + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → V) (w : J → ι → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ i ∈ s, ∑ j, ‖b i (U t (χ j)) - (w j i * turn (ω i * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ i ∈ s, ∑ j, ‖r i (U t (χ j)) - (ρ i : ℂ) • U t (χ j)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : V →L[ℂ] V, (∀ i ∈ s, B * adjoint (b i) = adjoint (b i) * B) → ‖∑ j, ⟪U t (χ j), B (U t (χ j))⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ M : J → ℝ → V ≃ₗᵢ[ℂ] V, (∀ j, Evolves U₀ (M j) (drive v ω s fun i => ρ i * w j i)) → ∑ j, ‖U t (χ j) - M j t (χ j)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 := by
  have sh : ∀ i ∈ s, ∀ Y, Word (fun i => adjoint (b i)) L s Y → ∑ _a : Unit, ‖r i ((1 : V →L[ℂ] V) (Y Φ)) - (ρ i : ℂ) • (1 : V →L[ℂ] V) (Y Φ)‖ ^ 2 ≤ (δ + L * η) ^ 2 := fun i hi Y hY => by
    rw [Fintype.sum_unique]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have e : r i ((1 : V →L[ℂ] V) (Y Φ)) - (ρ i : ℂ) • (1 : V →L[ℂ] V) (Y Φ) = Y (r i Φ - (ρ i : ℂ) • Φ) - (Y * r i - r i * Y) Φ := by
      simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply]
      abel
    rw [e]
    have a := (same_len (word_whole h.keeps hY) (r i Φ - (ρ i : ℂ) • Φ)).le.trans (near i hi)
    have c := ((Y * r i - r i * Y).le_opNorm Φ).trans (mul_le_mul_of_nonneg_right (word_slow (c := fun i => adjoint (b i)) (i := i) h.short (h.gentle i hi) (fun k ki => h.foreign i k (Ne.symm ki)) (word_more hY)) (norm_nonneg _))
    rw [one, mul_one] at c
    exact (norm_sub_le _ _).trans (add_le_add a c)
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := h.unchanging (sorts_one U₀ b v r s) le_rfl n0 one rest hL e0 T0 empty (ρ := fun _ : Unit => ρ) (fun _ => ρ1) (σ := δ + L * η) (by positivity) sh hG (hν.trans (by ring)) (hy.trans (by ring)) hz
  refine ⟨J, i, fun j => χ (j, ()), w, w1, (unit_sum fun x => ‖χ x‖ ^ 2).symm.trans sum, fun t t0 tT => ?_⟩
  obtain ⟨a, c, d, e⟩ := all t t0 tT
  simp only [unit_sum] at a c d e
  exact ⟨a, c, fun B hB => d B hB (fun _ => by rw [one_mul, mul_one]), fun M hM => e (fun x => M x.1) (fun x => hM x.1)⟩

end strength

#print axioms mink3
#print axioms cs
#print axioms sq_inner
#print axioms pairs_sum
#print axioms seen_sum
#print axioms squares
#print axioms near_sum
#print axioms iso_inner
#print axioms same_len
#print axioms pow_whole
#print axioms word_whole
#print axioms word_rate
#print axioms word_gap
#print axioms pow_slow
#print axioms word_slow
#print axioms forth
#print axioms drifts
#print axioms pull_sym
#print axioms Strong.keeps
#print axioms Strong.short
#print axioms Strong.puts
#print axioms Strong.undone
#print axioms Strong.fixed
#print axioms Strong.foreign
#print axioms Strong.gentle
#print axioms Strong.back_ticks
#print axioms Strong.star
#print axioms Strong.commutes
#print axioms Strong.disturbed
#print axioms Sorts.parts
#print axioms Sorts.shown
#print axioms Sorts.shaken
#print axioms Strong.steady
#print axioms Strong.felt
#print axioms Strong.forced
#print axioms squares'
#print axioms seen_sum'
#print axioms steps_sq
#print axioms Strong.kept
#print axioms Strong.returns
#print axioms Strong.stepped
#print axioms Strong.hands_by
#print axioms Strong.hands
#print axioms Strong.strengths
#print axioms Strong.shows
#print axioms Strong.divides
#print axioms Strong.mixed_by
#print axioms Strong.mixed
#print axioms Strong.unchanging_by
#print axioms Strong.unchanging
#print axioms Strong.matter_by
#print axioms Strong.matter
#print axioms sorts_one
#print axioms unit_sum
#print axioms Strong.sharp
end Strength
