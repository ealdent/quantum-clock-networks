import Matched

/- **All waves show one time.** `Matched` compares two clocks. This page compares one clock with any number of others at once. The others may run at other rates, if each rate is a whole multiple of the first one. After the comparison all of them show the time of the first clock. So every state that never changes is a mixture of histories in which all these clocks go on together. For the waves of a field this is a wave that moves by its law, with all its overtones. -/
namespace Allwaves
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Instants Within Unfolds Matched ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*} {p q : ι → V →L[ℂ] V} {L : ℕ} {Φ : V}

section one
variable {a b : V →L[ℂ] V} {w : ℂ} (h : Pair a b)
include h

/-- What is left after a comparison is turned by the difference like the answer says, up to `2 / L`. -/
theorem settled (hL : L ≠ 0) (hw : ‖w‖ = 1) (v : V) : ‖ahead a b (left a b L w v) - w • left a b L w v‖ ≤ 2 / L * ‖v‖ := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have ww : w * conj w = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  set u := ahead a b with hu
  have s : u (∑ l ∈ Finset.range L, conj w ^ l • (u ^ l) v) - w • ∑ l ∈ Finset.range L, conj w ^ l • (u ^ l) v = w • (conj w ^ L • (u ^ L) v - v) := by
    have g := Finset.sum_range_succ (fun l => conj w ^ l • (u ^ l) v) L
    have g' := Finset.sum_range_succ' (fun l => conj w ^ l • (u ^ l) v) L
    rw [g] at g'
    simp only [pow_zero, one_smul, ContinuousLinearMap.one_apply] at g'
    have m : u (∑ l ∈ Finset.range L, conj w ^ l • (u ^ l) v) = w • ∑ l ∈ Finset.range L, conj w ^ (l + 1) • (u ^ (l + 1)) v := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, smul_smul, pow_succ' (conj w), ← mul_assoc, ww, one_mul, pow_succ' u, ContinuousLinearMap.mul_apply]
    rw [m, ← smul_sub]
    refine congrArg _ ?_
    rw [sub_eq_sub_iff_add_eq_add, ← g', add_comm]
  have e : left a b L w v = ((L : ℝ)⁻¹ : ℂ) • ∑ l ∈ Finset.range L, conj w ^ l • (u ^ l) v := by
    rw [left, ask, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_smul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt L0.le, Complex.ofReal_inv]
    rfl
  rw [e, map_smul, smul_comm w, ← smul_sub, s, norm_smul, norm_smul, hw, one_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg L0.le, div_mul_eq_mul_div, inv_mul_eq_div]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_pow, RCLike.norm_conj, hw, one_pow, one_mul]
  have := Foretold.pow_small h.ahead_le L v
  linarith

/-- The chances of all answers together are at most the whole chance. -/
theorem left_all (hL : L ≠ 0) (v : V) : ∑ k : Fin L, ‖left a b L (mark L ^ (k : ℕ)) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have e := left_len (a := a) (b := b) hL 1 v
  simp only [ContinuousLinearMap.one_apply] at e
  rw [e, inv_mul_le_iff₀ L0]
  refine (Finset.sum_le_card_nsmul _ _ (‖v‖ ^ 2) fun l _ => ?_).trans_eq (by simp)
  exact pow_le_pow_left₀ (norm_nonneg _) (Foretold.pow_small h.ahead_le l v) 2

omit h [CompleteSpace V] in
theorem mark_one (L k : ℕ) : ‖mark L ^ k‖ = 1 := by rw [norm_pow, mark_norm, one_pow]

omit h in
/-- Whatever commutes with the difference goes through the comparison. -/
theorem through {R : V →L[ℂ] V} (com : Commute R (ahead a b)) (v : V) : R (left a b L w v) = left a b L w (R v) := by
  simp only [left, ask, map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, map_sum]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun l _ => congrArg _ ?_))
  rw [← ContinuousLinearMap.mul_apply, (com.pow_right l).eq, ContinuousLinearMap.mul_apply]

end one

/-- The products of steps of the differences, each made fewer than `L` times. -/
inductive Word [DecidableEq ι] (D : ι → V →L[ℂ] V) (L : ℕ) : Finset ι → (V →L[ℂ] V) → Prop
  | none : Word D L ∅ 1
  | more {s : Finset ι} {i : ι} {l : ℕ} {Y : V →L[ℂ] V} : i ∉ s → l < L → Word D L s Y → Word D L (insert i s) (D i ^ l * Y)

/-- **Many comparisons, one after the other.** Compare the pairs of clocks `p i` and `q i` for all `i` in the finite set `s`, each with `L` marks. The differences do not disturb each other. What is left is a finite family of states `χ j`, one for each list of answers `w j`.

* What does not disturb the differences and only multiplies `Φ` by a number does the same to each of them. So if `Φ` never changes, none of them does.
* Their chances add up to at most the whole one.
* In each of them, every difference is what the answer says, up to `4 / L` in the mean square over the family.
* All together show what `Φ` shows after some steps of the differences. So they show the same as `Φ`, if these steps change nothing. -/
theorem compared [DecidableEq ι] (h : ∀ i, Pair (p i) (q i)) (com : ∀ i j, Commute (ahead (p i) (q i)) (ahead (p j) (q j))) (hL : L ≠ 0) (Φ : V) (s : Finset ι) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → V) (w : J → ι → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ (∀ R : V →L[ℂ] V, (∀ i ∈ s, Commute R (ahead (p i) (q i))) → ∀ c : ℂ, R Φ = c • Φ → ∀ j, R (χ j) = c • χ j) ∧ ∑ j, ‖χ j‖ ^ 2 ≤ ‖Φ‖ ^ 2 ∧
      (∀ i ∈ s, ∑ j, ‖ahead (p i) (q i) (χ j) - w j i • χ j‖ ^ 2 ≤ 4 / L * ‖Φ‖ ^ 2) ∧
      ∀ (X X' : V →L[ℂ] V) (z : ℂ) (r : ℝ), (∀ Y, Word (fun i => ahead (p i) (q i)) L s Y → ‖⟪X (Y Φ), X' (Y Φ)⟫_ℂ - z‖ ≤ r) → ‖∑ j, ⟪X (χ j), X' (χ j)⟫_ℂ - z‖ ≤ r := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, fun _ => Φ, fun _ _ => 1, fun _ _ => by simp, fun R _ c hc _ => hc, by simp, fun i hi => absurd hi (Finset.notMem_empty i), fun X X' z r H => by simpa using H 1 Word.none⟩
  | insert i s hi ih =>
    obtain ⟨J, _, χ, w, w1, turn, chance, near, seen⟩ := ih
    refine ⟨J × Fin L, inferInstance, fun x => left (p i) (q i) L (mark L ^ (x.2 : ℕ)) (χ x.1), fun x => Function.update (w x.1) i (mark L ^ (x.2 : ℕ)), fun x k => ?_, fun R hR c hc x => ?_, ?_, fun k hk => ?_, fun X X' z r H => ?_⟩
    · show ‖Function.update (w x.1) i (mark L ^ (x.2 : ℕ)) k‖ = 1
      by_cases e : k = i
      · rw [e, Function.update_self]; exact mark_one L _
      · rw [Function.update_of_ne e]; exact w1 _ _
    · rw [through (hR i (Finset.mem_insert_self i s)), turn R (fun k hk => hR k (Finset.mem_insert_of_mem hk)) c hc]
      simp only [left, map_smul]
      rw [smul_comm]
    · rw [Fintype.sum_prod_type]
      exact (Finset.sum_le_sum fun j _ => left_all (h i) hL (χ j)).trans chance
    · rw [Fintype.sum_prod_type]
      by_cases e : k = i
      · subst e
        have : ∀ j, ∑ y : Fin L, ‖ahead (p k) (q k) (left (p k) (q k) L (mark L ^ (y : ℕ)) (χ j)) - Function.update (w j) k (mark L ^ (y : ℕ)) k • left (p k) (q k) L (mark L ^ (y : ℕ)) (χ j)‖ ^ 2 ≤ 4 / L * ‖χ j‖ ^ 2 := fun j => by
          refine (Finset.sum_le_card_nsmul _ _ ((2 / L * ‖χ j‖) ^ 2) fun y _ => ?_).trans_eq ?_
          · rw [Function.update_self]
            exact pow_le_pow_left₀ (norm_nonneg _) (settled (h k) hL (mark_one L _) _) 2
          · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
            ring
        refine (Finset.sum_le_sum fun j _ => this j).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left chance (by positivity)
      · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (near k (Finset.mem_of_mem_insert_of_ne hk e))
        refine le_trans (Finset.sum_le_sum fun y _ => ?_) (left_all (h i) hL (ahead (p k) (q k) (χ j) - w j k • χ j))
        show ‖ahead (p k) (q k) (left (p i) (q i) L (mark L ^ (y : ℕ)) (χ j)) - Function.update (w j) i (mark L ^ (y : ℕ)) k • left (p i) (q i) L (mark L ^ (y : ℕ)) (χ j)‖ ^ 2 ≤ _
        rw [Function.update_of_ne e, through (com k i)]
        simp only [left, map_sub, map_smul, smul_sub, smul_comm (w j k)]
        exact le_rfl
    · have step : ∑ x : J × Fin L, ⟪X (left (p i) (q i) L (mark L ^ (x.2 : ℕ)) (χ x.1)), X' (left (p i) (q i) L (mark L ^ (x.2 : ℕ)) (χ x.1))⟫_ℂ = (L : ℂ)⁻¹ * ∑ l ∈ Finset.range L, ∑ j, ⟪(X * ahead (p i) (q i) ^ l) (χ j), (X' * ahead (p i) (q i) ^ l) (χ j)⟫_ℂ := by
        rw [Fintype.sum_prod_type, Finset.sum_comm (s := Finset.range L), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have t := left_sum (a := p i) (b := q i) hL (adjoint X * X') (χ j)
        have a : ∀ u u' : V, ⟪u, (adjoint X * X') u'⟫_ℂ = ⟪X u, X' u'⟫_ℂ := fun u u' => by rw [ContinuousLinearMap.mul_apply, adjoint_inner_right]
        simp only [a] at t
        exact t
      have each : ∀ l ∈ Finset.range L, ‖∑ j, ⟪(X * ahead (p i) (q i) ^ l) (χ j), (X' * ahead (p i) (q i) ^ l) (χ j)⟫_ℂ - z‖ ≤ r := fun l hl =>
        seen (X * ahead (p i) (q i) ^ l) (X' * ahead (p i) (q i) ^ l) z r fun Y hY => by
          have := H (ahead (p i) (q i) ^ l * Y) (Word.more (D := fun i => ahead (p i) (q i)) hi (Finset.mem_range.mp hl) hY)
          simpa only [ContinuousLinearMap.mul_apply] using this
      have L1 : (L : ℂ) ≠ 0 := by exact_mod_cast hL
      have e : (L : ℂ)⁻¹ * ∑ l ∈ Finset.range L, ∑ j, ⟪(X * ahead (p i) (q i) ^ l) (χ j), (X' * ahead (p i) (q i) ^ l) (χ j)⟫_ℂ - z = (L : ℂ)⁻¹ * ∑ l ∈ Finset.range L, (∑ j, ⟪(X * ahead (p i) (q i) ^ l) (χ j), (X' * ahead (p i) (q i) ^ l) (χ j)⟫_ℂ - z) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ L1]
      rw [step, e, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ L0]
      exact (norm_sum_le_of_le _ each).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])

/-- **One clock and others that run at whole multiples of its rate.** The hand `a` is turned by the law at the rate `ω`, and the hand `b i` at the rate `m i ω`.

* `full`: the first hand can be set back from every position. This holds for a wave of a field.
* `apart`, `free`, `others`: the clocks do not disturb each other. -/
structure Choir (U : ℝ → V ≃ₗᵢ[ℂ] V) (a : V →L[ℂ] V) (b : ι → V →L[ℂ] V) (m : ι → ℕ) (ω : ℝ) : Prop where
  full : a * adjoint a = 1
  short : ‖a‖ ≤ 1
  small : ∀ i, ‖b i‖ ≤ 1
  apart : ∀ i, a * b i = b i * a
  free : ∀ i, adjoint a * b i = b i * adjoint a
  others : ∀ i j, b i * b j = b j * b i
  first : ∀ t v, a (U t v) = turn (ω * t) • U t (a v)
  second : ∀ i t v, b i (U t v) = turn (m i * ω * t) • U t (b i v)
  some : ∀ i, m i ≠ 0
  runs : ω ≠ 0

variable {U : ℝ → V ≃ₗᵢ[ℂ] V} {a : V →L[ℂ] V} {b : ι → V →L[ℂ] V} {m : ι → ℕ} {ω : ℝ}

/-- How far the clock `i` is ahead of the first one, in steps of its own hand. -/
noncomputable def lead (a : V →L[ℂ] V) (b : ι → V →L[ℂ] V) (m : ι → ℕ) (i : ι) : V →L[ℂ] V := ahead (a ^ m i) (b i)

section choir
variable (h : Choir U a b m ω)
include h

theorem Choir.two (i : ι) : Two U (a ^ m i) (b i) (m i * ω) where
  short := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact Foretold.pow_small (fun v => (a.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h.short)) _ v
  small := h.small i
  apart := (Commute.pow_left (show Commute a (b i) from h.apart i) _).eq
  free := by
    have star : adjoint (a ^ m i) = adjoint a ^ m i := star_pow a _
    rw [star]
    exact (Commute.pow_left (show Commute (adjoint a) (b i) from h.free i) _).eq
  first t v := turn_steps h.first (m i) t v
  second := h.second i
  runs := mul_ne_zero (by exact_mod_cast h.some i) h.runs

theorem Choir.com (i j : ι) : Commute (lead a b m i) (lead a b m j) := by
  have star : ∀ i, adjoint (a ^ m i) = adjoint a ^ m i := fun i => star_pow a _
  have f : ∀ i j, Commute (adjoint a ^ m i) (b j) := fun i j => Commute.pow_left (show Commute (adjoint a) (b j) from h.free j) _
  rw [lead, lead, ahead, ahead, star, star]
  exact ((Commute.pow_pow (Commute.refl _) _ _).mul_right (f i j)).mul_left (((f j i).symm).mul_right (h.others i j))

/-- The hand of the clock `i` is the first hand, moved `m i` steps, after the difference of the two. -/
theorem Choir.again (i : ι) (v : V) : b i v = (a ^ m i) (lead a b m i v) := by
  have star : adjoint (a ^ m i) = adjoint a ^ m i := star_pow a _
  have f : ∀ n : ℕ, a ^ n * adjoint a ^ n = 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc a, h.full, one_mul, ih]
  rw [lead, ahead, star, ← ContinuousLinearMap.mul_apply, ← mul_assoc, f, one_mul]

/-- The difference of the clocks does not change by the law. -/
theorem Choir.steady (i : ι) (t : ℝ) : Commute ((U t).toContinuousLinearEquiv : V →L[ℂ] V) (lead a b m i) :=
  ContinuousLinearMap.ext fun v => ((h.two i).steady t v).symm

omit [CompleteSpace V] h in
theorem mean_one (a : V →L[ℂ] V) : mean (fun _ : Unit => a) = a := ContinuousLinearMap.ext fun v => by rw [mean_apply]; simp

/-- A state, brought to the length one. -/
noncomputable def whole (χ : V) : V := ((‖χ‖⁻¹ : ℝ) : ℂ) • χ

omit h [CompleteSpace V] in
theorem whole_norm (C : V →L[ℂ] V) (χ : V) : ‖C (whole χ)‖ = ‖χ‖⁻¹ * ‖C χ‖ := by rw [whole, map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm]

/-- **One history in which all clocks go on together.** Take what is left after the comparisons, and make a history from it with the first clock alone. The law moves it. The first clock shows the time in it. Every other clock points where a clock with its rate has to point at this time, once it is set back by the answer. -/
theorem Choir.story {T : ℝ} [Fact (0 < T)] {χ : V} {s : Finset ι} {w : ι → ℂ} (some : χ ≠ 0) (w1 : ∀ i, ‖w i‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t χ = p • χ) (round : ∃ z : ℤ, ω * T = 2 * Real.pi * z) {K : ℕ} (hK : K ≠ 0) {δ ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2) (clear : (1 - ε ^ 2) * ‖χ‖ ^ 2 ≤ ‖(a ^ (K - 1)) χ‖ ^ 2) (near : ∀ i ∈ s, ‖lead a b m i χ - w i • χ‖ ≤ δ * ‖χ‖) :
    (∀ r t, ∃ p : ℂ, ‖p‖ = 1 ∧ told (fun _ : Unit => a) (whole χ) K ω (t + r) = p • U r (told (fun _ : Unit => a) (whole χ) K ω t)) ∧ Clock (fun _ => a) (told (fun _ : Unit => a) (whole χ) K ω) T ω (4 / √K) ∧
    (∀ i ∈ s, ∀ t, 0 ≤ t → t < T → ‖b i (told (fun _ : Unit => a) (whole χ) K ω t) - (w i * turn (m i * ω * t)) • told (fun _ : Unit => a) (whole χ) K ω t‖ ≤ 2 * √K * δ + m i * (4 / √K)) ∧
    ∀ B : V →L[ℂ] V, B * a = a * B → ‖(given T (told (fun _ : Unit => a) (whole χ) K ω) 1 fun _ => B) - ⟪whole χ, B (whole χ)⟫_ℂ‖ ≤ 4 * ε * ‖B‖ := by
  have x0 : 0 < ‖χ‖ := norm_pos_iff.mpr some
  have K0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have s0 : 0 < √(K : ℝ) := Real.sqrt_pos.mpr K0
  have crowd : Crowd U (fun _ : Unit => a) (whole χ) K ω 0 ε :=
    { one := by have := whole_norm 1 χ; rwa [ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, inv_mul_cancel₀ x0.ne'] at this
      small := fun _ => h.short
      separate := fun _ _ => rfl
      agree := fun _ _ => by rw [sub_self, norm_zero]
      clear := fun _ => by
        rw [whole_norm, mul_pow, inv_pow, le_inv_mul_iff₀ (by positivity), mul_comm]
        exact clear
      pos := e0
      rest := fun t => by
        obtain ⟨p, hp⟩ := rest t
        exact ⟨p, by rw [whole, map_smul, hp, smul_comm]⟩
      ticks := fun t _ v => h.first t v
      runs := h.runs }
  have fits : ((K : ℝ) - 1) * 0 + ε ≤ 1 / 2 := by linarith
  obtain ⟨law, clock, mix⟩ := crowd.history (T := T) round hK fits
  have c4 : 2 * (√(K : ℝ) * 0 + 2 / √K) = 4 / √K := by ring
  have c0 := clock ()
  rw [c4] at c0
  refine ⟨law, c0, fun i hi t t0 tT => ?_, fun B hB => ?_⟩
  · set ψ := told (fun _ : Unit => a) (whole χ) K ω t with hψ
    set N := ‖ask (mean fun _ : Unit => a) K 1 (whole χ)‖ with hN
    have we := abs_le.mp (crowd.weight hK)
    rw [← hN] at we
    have Ni : N⁻¹ ≤ 2 := by
      have N0 : 0 ≤ N := norm_nonneg _
      have N2 : 1 / 2 ≤ N := by nlinarith [we.1]
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    set A := ask a K (turn (ω * t)) with hA
    have hψ' : ψ = ((N⁻¹ : ℝ) : ℂ) • A (whole χ) := by rw [hψ, told, ← hN, mean_one]
    have comA : ∀ C : V →L[ℂ] V, Commute a C → ∀ v, C (A v) = A (C v) := fun C hC v => by
      simp only [hA, ask, map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun l _ => congrArg _ ?_)
      rw [← ContinuousLinearMap.mul_apply, ← (hC.pow_left l).eq, ContinuousLinearMap.mul_apply]
    have am : ∀ v, ‖(a ^ m i) v‖ ≤ ‖v‖ := Foretold.pow_small (fun v => (a.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h.short)) _
    have p1 : b i ψ - w i • (a ^ m i) ψ = ((N⁻¹ : ℝ) : ℂ) • A ((a ^ m i) ((lead a b m i - w i • (1 : V →L[ℂ] V)) (whole χ))) := by
      rw [hψ', map_smul, map_smul, smul_comm (w i), ← smul_sub, comA _ (h.apart i), comA _ (Commute.pow_right (Commute.refl a) _), h.again, ← map_smul A, ← map_sub A]
      congr 2
      rw [← map_smul, ← map_sub]
      rfl
    have sz : (√(K : ℝ))⁻¹ * K = √K := by rw [inv_mul_eq_div, div_eq_iff s0.ne', Real.mul_self_sqrt K0.le]
    have p2 : ‖b i ψ - w i • (a ^ m i) ψ‖ ≤ 2 * √K * δ := by
      have q1 : ‖(lead a b m i - w i • (1 : V →L[ℂ] V)) (whole χ)‖ ≤ δ := by
        rw [whole_norm, inv_mul_le_iff₀ x0, mul_comm]
        exact near i hi
      have q2 : ‖A ((a ^ m i) ((lead a b m i - w i • (1 : V →L[ℂ] V)) (whole χ)))‖ ≤ √K * δ := by
        refine (A.le_opNorm _).trans (mul_le_mul ?_ ((am _).trans q1) (norm_nonneg _) s0.le)
        exact (ask_small h.short K (turn_norm _)).trans_eq sz
      have N0 : 0 ≤ N⁻¹ := inv_nonneg.mpr (norm_nonneg _)
      rw [p1, norm_smul, Complex.norm_real, Real.norm_of_nonneg N0, mul_assoc]
      exact mul_le_mul Ni q2 (norm_nonneg _) (by norm_num)
    have p3 : ‖(a ^ m i) ψ - turn (ω * t) ^ m i • ψ‖ ≤ m i * (4 / √K) := by
      rw [steps]
      refine (norm_sum_le_of_le _ fun l _ => (?_ : _ ≤ 4 / √K)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      rw [norm_smul, norm_pow, turn_norm, one_pow, one_mul]
      exact (Foretold.pow_small (fun v => (a.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h.short)) _ _).trans (c0.shows t t0 tT)
    have tm : ∀ n : ℕ, turn (n * ω * t) = turn (ω * t) ^ n := fun n => by
      induction n with
      | zero => simp [turn]
      | succ n ih => rw [pow_succ, ← ih, mul_comm, ← turn_add]; congr 1; push_cast; ring
    have e : b i ψ - (w i * turn (m i * ω * t)) • ψ = (b i ψ - w i • (a ^ m i) ψ) + w i • ((a ^ m i) ψ - turn (ω * t) ^ m i • ψ) := by
      rw [tm, smul_sub, smul_smul]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add p2 ?_)
    rw [norm_smul, w1, one_mul]
    exact p3
  · have := mix () B hB
    rwa [mul_zero, zero_add] at this

end choir

/-- **`Φ` is a mixture of histories in which many clocks go on together, up to `x`.** There is one history `ψ j` for each list `w j` of answers, with a weight `p j`. The weights add up to one, up to `2 x`. In each history that has a weight:

* the state at a later time is what the law `U` makes of the state at the earlier time,
* the first clock `a` shows the time, up to `5 / √K`,
* every other clock `b i` with `i` in `s` shows the same time, up to `5 m i / √K`: at the time `t` its hand points at `m i ω t`, counted from the answer `w j i`.

For everything that leaves the first clock and the differences of the clocks alone, `Φ` shows the average over these histories and over all times, up to `6 x`. -/
def Chorus (U : ℝ → V ≃ₗᵢ[ℂ] V) (a : V →L[ℂ] V) (b : ι → V →L[ℂ] V) (m : ι → ℕ) (s : Finset ι) (T : ℝ) [Fact (0 < T)] (ω : ℝ) (Φ : V) (K : ℕ) (x : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (w : J → ι → ℂ) (ψ : J → ℝ → V), (∀ j, 0 ≤ p j) ∧ (∀ j i, ‖w j i‖ = 1) ∧ 1 - 2 * x ≤ ∑ j, p j ∧ ∑ j, p j ≤ 1 ∧
    (∀ j, p j ≠ 0 → (∀ r t, ∃ q : ℂ, ‖q‖ = 1 ∧ ψ j (t + r) = q • U r (ψ j t)) ∧ Clock (fun _ => a) (ψ j) T ω (5 / √K) ∧ ∀ i ∈ s, ∀ t, 0 ≤ t → t < T → ‖b i (ψ j t) - (w j i * turn (m i * ω * t)) • ψ j t‖ ≤ 5 * m i / √K) ∧
    ∀ B : V →L[ℂ] V, B * a = a * B → (∀ i ∈ s, Commute B (lead a b m i)) → ‖∑ j, (p j : ℂ) * given T (ψ j) 1 (fun _ => B) - ⟪Φ, B Φ⟫_ℂ‖ ≤ 6 * x * ‖B‖

omit [CompleteSpace V] in
/-- A product of steps never makes a state longer, and it goes through everything that leaves the steps alone. -/
theorem Word.tame [DecidableEq ι] {D : ι → V →L[ℂ] V} (small : ∀ i v, ‖D i v‖ ≤ ‖v‖) {s : Finset ι} {Y : V →L[ℂ] V} (hY : Word D L s Y) : (∀ v, ‖Y v‖ ≤ ‖v‖) ∧ ∀ B : V →L[ℂ] V, (∀ i ∈ s, Commute B (D i)) → Commute B Y := by
  induction hY with
  | none => exact ⟨fun v => le_rfl, fun B _ => Commute.one_right B⟩
  | more hi _ _ ih => exact ⟨fun v => (Foretold.pow_small (small _) _ _).trans (ih.1 v), fun B hB => ((hB _ (Finset.mem_insert_self _ _)).pow_right _).mul_right (ih.2 B fun k hk => hB k (Finset.mem_insert_of_mem hk))⟩

/-- **All clocks go on together.** The state `Φ` never changes. There is one clock `a` in it, and there are `n` others, `b i` with `i` in `s`, that run at whole multiples of its rate. They need not know anything of each other. Compare each of them with the first one with `L ≥ 4 n K ^ 2 / x ^ 3` marks. `high` says that there is enough in the clocks: after fewer than `L` steps of each difference and `K - 1` steps of the first hand something is still found, except with a chance of at most `x ^ 4`. Then `Φ` is a mixture of histories in which all these clocks show one time. -/
theorem Choir.all {T : ℝ} [Fact (0 < T)] [DecidableEq ι] (h : Choir U a b m ω) (s : Finset ι) (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (round : ∃ z : ℤ, ω * T = 2 * Real.pi * z) {K : ℕ} (hK : K ≠ 0) (hL : L ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 4) (many : 4 * s.card * K ^ 2 / x ^ 3 ≤ L)
    (high : ∀ Y, Word (lead a b m) L s Y → 1 - x ^ 4 ≤ ‖(a ^ (K - 1)) (Y Φ)‖ ^ 2) : Chorus U a b m s T ω Φ K x := by
  classical
  have K0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have s0 : 0 < √(K : ℝ) := Real.sqrt_pos.mpr K0
  obtain ⟨J, _, χ, w, w1, phase, chance, near, seen⟩ := compared (p := fun i => a ^ m i) (q := b) (fun i => (h.two i).toPair) h.com hL Φ s
  rw [one, one_pow] at chance
  simp only [one, one_pow, mul_one] at near
  have x2 : x ^ 2 ≤ x / 4 := by nlinarith
  have x4 : x ^ 4 ≤ x ^ 2 / 16 := by nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (show x ^ 2 ≤ 1 / 16 by nlinarith))]
  have small : ∀ i v, ‖lead a b m i v‖ ≤ ‖v‖ := fun i v => (h.two i).toPair.ahead_le v
  have am : ∀ n v, ‖(a ^ n) v‖ ≤ ‖v‖ := fun n v => Foretold.pow_small (fun v => (a.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) h.short)) n v
  -- The sum of what the first clock still finds.
  have clear : 1 - x ^ 4 ≤ ∑ j, ‖(a ^ (K - 1)) (χ j)‖ ^ 2 := by
    have := seen (a ^ (K - 1)) (a ^ (K - 1)) 1 (x ^ 4) fun Y hY => by
      have hi := high Y hY
      have lo : ‖(a ^ (K - 1)) (Y Φ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ((am _ _).trans (((Word.tame small hY).1 Φ).trans one.le))
      rw [inner_self_eq_norm_sq_to_K]
      have e : ((‖(a ^ (K - 1)) (Y Φ)‖ : ℂ)) ^ 2 - 1 = ((‖(a ^ (K - 1)) (Y Φ)‖ ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
      refine (congrArg norm e).trans_le ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have e : ∑ j, ⟪(a ^ (K - 1)) (χ j), (a ^ (K - 1)) (χ j)⟫_ℂ - 1 = ((∑ j, ‖(a ^ (K - 1)) (χ j)‖ ^ 2 - 1 : ℝ) : ℂ) := by
      push_cast
      simp only [inner_self_eq_norm_sq_to_K]
      rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs] at this
    linarith [(abs_le.mp this).1]
  let good : J → Prop := fun j => χ j ≠ 0 ∧ (1 - x ^ 2) * ‖χ j‖ ^ 2 ≤ ‖(a ^ (K - 1)) (χ j)‖ ^ 2 ∧ ∀ i ∈ s, ‖lead a b m i (χ j) - w j i • χ j‖ ≤ x / K * ‖χ j‖
  -- What the answers that are not good weigh.
  have each : ∀ j, (if good j then 0 else ‖χ j‖ ^ 2) ≤ (‖χ j‖ ^ 2 - ‖(a ^ (K - 1)) (χ j)‖ ^ 2) / x ^ 2 + ∑ i ∈ s, ‖lead a b m i (χ j) - w j i • χ j‖ ^ 2 / (x / K) ^ 2 := fun j => by
    have n1 : 0 ≤ (‖χ j‖ ^ 2 - ‖(a ^ (K - 1)) (χ j)‖ ^ 2) / x ^ 2 := div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (am _ _) 2)) (sq_nonneg x)
    have n2 : ∀ i ∈ s, 0 ≤ ‖lead a b m i (χ j) - w j i • χ j‖ ^ 2 / (x / K) ^ 2 := fun i _ => by positivity
    split_ifs with g
    · exact add_nonneg n1 (Finset.sum_nonneg n2)
    · by_cases z : χ j = 0
      · refine le_trans (le_of_eq ?_) (add_nonneg n1 (Finset.sum_nonneg n2))
        rw [z, norm_zero, zero_pow two_ne_zero]
      · by_cases c : (1 - x ^ 2) * ‖χ j‖ ^ 2 ≤ ‖(a ^ (K - 1)) (χ j)‖ ^ 2
        · have : ∃ i ∈ s, x / K * ‖χ j‖ < ‖lead a b m i (χ j) - w j i • χ j‖ := by
            by_contra hh
            push_neg at hh
            exact g ⟨z, c, hh⟩
          obtain ⟨i, hi, lt⟩ := this
          have : ‖χ j‖ ^ 2 ≤ ‖lead a b m i (χ j) - w j i • χ j‖ ^ 2 / (x / K) ^ 2 := by
            rw [le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
            exact pow_le_pow_left₀ (by positivity) lt.le 2
          linarith [Finset.single_le_sum n2 hi]
        · push_neg at c
          have : ‖χ j‖ ^ 2 ≤ (‖χ j‖ ^ 2 - ‖(a ^ (K - 1)) (χ j)‖ ^ 2) / x ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            linarith
          linarith [Finset.sum_nonneg n2]
  have bad : ∑ j, (if good j then 0 else ‖χ j‖ ^ 2) ≤ 5 / 4 * x := by
    refine (Finset.sum_le_sum fun j _ => each j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_comm]
    have b1 : (∑ j, ‖χ j‖ ^ 2 - ∑ j, ‖(a ^ (K - 1)) (χ j)‖ ^ 2) / x ^ 2 ≤ x ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : x ^ 2 * x ^ 2 = x ^ 4 := by ring
      linarith
    have b2 : ∑ i ∈ s, ∑ j, ‖lead a b m i (χ j) - w j i • χ j‖ ^ 2 / (x / K) ^ 2 ≤ x := by
      have : ∀ i ∈ s, ∑ j, ‖lead a b m i (χ j) - w j i • χ j‖ ^ 2 / (x / K) ^ 2 ≤ 4 / L / (x / K) ^ 2 := fun i hi => by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (near i hi) (by positivity)
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have e : (s.card : ℝ) * (4 / L / (x / K) ^ 2) = 4 * s.card * K ^ 2 / x ^ 3 * (x / L) := by field_simp
      rw [e]
      calc _ ≤ L * (x / L) := mul_le_mul_of_nonneg_right many (by positivity)
        _ = x := by field_simp
    linarith
  have part : ∑ j, ‖χ j‖ ^ 2 = ∑ j, (if good j then ‖χ j‖ ^ 2 else 0) + ∑ j, (if good j then 0 else ‖χ j‖ ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have low : 1 - x ^ 4 ≤ ∑ j, ‖χ j‖ ^ 2 := clear.trans (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (am _ _) 2)
  have story : ∀ j, good j → _ := fun j g => h.story (T := T) (s := s) (w := w j) g.1 (w1 j) (fun t => by
    obtain ⟨p, hp⟩ := rest t
    exact ⟨p, phase _ (fun i _ => h.steady i t) p hp j⟩) round hK x0.le (by linarith) g.2.1 g.2.2
  refine ⟨J, inferInstance, fun j => if good j then ‖χ j‖ ^ 2 else 0, w, fun j => told (fun _ : Unit => a) (whole (χ j)) K ω, fun j => ?_, w1, ?_, ?_, fun j pj => ?_, fun B hB hD => ?_⟩
  · dsimp only
    split_ifs
    · positivity
    · exact le_rfl
  · linarith
  · have : 0 ≤ ∑ j, (if good j then 0 else ‖χ j‖ ^ 2) := Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    linarith
  · have g : good j := by
      by_contra n
      exact pj (if_neg n)
    obtain ⟨law, c, others, -⟩ := story j g
    have le : 4 / √(K : ℝ) ≤ 5 / √K := by gcongr; norm_num
    refine ⟨law, ⟨c.one, c.small, fun t t0 t1 => (c.shows t t0 t1).trans le, c.runs, c.round⟩, fun i hi t t0 t1 => (others i hi t t0 t1).trans ?_⟩
    have e : 2 * √(K : ℝ) * (x / K) = 2 * x / √K := by
      rw [mul_div_assoc', div_eq_div_iff K0.ne' s0.ne']
      linear_combination (2 * x) * Real.mul_self_sqrt K0.le
    have m1 : (1 : ℝ) ≤ m i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (h.some i)
    rw [e, mul_div_assoc', ← add_div]
    gcongr
    linarith
  · have sees : ‖∑ j, ⟪χ j, B (χ j)⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ x ^ 2 * ‖B‖ := by
      have := seen 1 B ⟪Φ, B Φ⟫_ℂ (x ^ 2 * ‖B‖) fun Y hY => by
        obtain ⟨le, thr⟩ := Word.tame small hY
        have e : B (Y Φ) = Y (B Φ) := by rw [← ContinuousLinearMap.mul_apply, (thr B hD).eq, ContinuousLinearMap.mul_apply]
        rw [ContinuousLinearMap.one_apply, e]
        have hi : 1 - (x ^ 2) ^ 2 ≤ ‖Y Φ‖ ^ 2 := by
          have : (x ^ 2) ^ 2 = x ^ 4 := by ring
          rw [this]
          exact (high Y hY).trans (pow_le_pow_left₀ (norm_nonneg _) (am _ _) 2)
        refine (Unfolds.keeps le (sq_nonneg x) one hi (B Φ)).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg x))
        exact (B.le_opNorm Φ).trans_eq (by rw [one, mul_one])
      simpa only [ContinuousLinearMap.one_apply] using this
    have term : ∀ j, ‖((if good j then ‖χ j‖ ^ 2 else 0 : ℝ) : ℂ) * given T (told (fun _ : Unit => a) (whole (χ j)) K ω) 1 (fun _ => B) - ⟪χ j, B (χ j)⟫_ℂ‖ ≤ ‖χ j‖ ^ 2 * (4 * x * ‖B‖) + (if good j then 0 else ‖χ j‖ ^ 2) * ‖B‖ := fun j => by
      split_ifs with g
      · obtain ⟨-, -, -, mix⟩ := story j g
        have n0 : 0 < ‖χ j‖ := norm_pos_iff.mpr g.1
        have e : ⟪χ j, B (χ j)⟫_ℂ = ((‖χ j‖ ^ 2 : ℝ) : ℂ) * ⟪whole (χ j), B (whole (χ j))⟫_ℂ := by
          rw [whole, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          have : ‖χ j‖ ^ 2 * ‖χ j‖⁻¹ * ‖χ j‖⁻¹ = 1 := by field_simp
          rw [this, Complex.ofReal_one, one_mul]
        rw [e, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left (mix B hB) (by positivity)
      · rw [Complex.ofReal_zero, zero_mul, zero_sub, norm_neg]
        have : ‖⟪χ j, B (χ j)⟫_ℂ‖ ≤ ‖χ j‖ ^ 2 * ‖B‖ := by
          refine (norm_inner_le_norm _ _).trans ?_
          have := mul_le_mul_of_nonneg_left (B.le_opNorm (χ j)) (norm_nonneg (χ j))
          linarith
        have : 0 ≤ ‖χ j‖ ^ 2 * (4 * x * ‖B‖) := by positivity
        linarith
    have tot : ‖∑ j, ((if good j then ‖χ j‖ ^ 2 else 0 : ℝ) : ℂ) * given T (told (fun _ : Unit => a) (whole (χ j)) K ω) 1 (fun _ => B) - ∑ j, ⟪χ j, B (χ j)⟫_ℂ‖ ≤ (4 * x + 5 / 4 * x) * ‖B‖ := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le_of_le _ fun j _ => term j).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, add_mul]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right bad (norm_nonneg _))
      exact mul_le_of_le_one_left (by positivity) chance
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j, ⟪χ j, B (χ j)⟫_ℂ) _).trans ((add_le_add tot sees).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

#print axioms settled
#print axioms left_all
#print axioms mark_one
#print axioms through
#print axioms compared
#print axioms Choir.two
#print axioms Choir.com
#print axioms Choir.again
#print axioms Choir.steady
#print axioms mean_one
#print axioms whole_norm
#print axioms Choir.story
#print axioms Word.tame
#print axioms Choir.all
end Allwaves
