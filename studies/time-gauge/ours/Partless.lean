import Retold
import Roughly

/- **Time without parts.** Here nobody says what the parts of the universe are. There is an energy, one unchanging state, and a question that can be asked about the whole, with a hand `M` as the answer. The theorem on the emergence of time needs one thing of `M`: it must matter little in which order `M` and its opposite act. The number `κ` says how much it matters. Parts are only one way to make `κ` small. Hands that nearly commute do as well, with the error given. -/
namespace Partless
open scoped InnerProductSpace ComplexConjugate
open Accord Instants OneTime Retold ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {go : ℝ → V →ₗᵢ[ℂ] V} {ω : ℝ} {Ψ : V} {K : ℕ} {M : V →L[ℂ] V}

/-- A question about an unchanging universe whose answer turns at the rate `ω`. There are no clocks and no parts in this definition. The order of `M` and its opposite matters by at most `κ`. -/
structure Asked (go : ℝ → V →ₗᵢ[ℂ] V) (ω : ℝ) (Ψ : V) (M : V →L[ℂ] V) (κ : ℝ) : Prop where
  one : ‖Ψ‖ = 1
  rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ
  runs : ω ≠ 0
  small : ‖M‖ ≤ 1
  ticks : ∀ t v, M (go t v) = turn (ω * t) • go t (M v)
  loose : 0 ≤ κ
  calm : ∀ Φ, ‖adjoint M Φ‖ ^ 2 ≤ ‖M Φ‖ ^ 2 + κ * ‖Φ‖ ^ 2

theorem Asked.phase {κ : ℝ} (h : Asked go ω Ψ M κ) (t : ℝ) : ∃ p : ℂ, ‖p‖ = 1 ∧ go t Ψ = p • Ψ := by
  obtain ⟨p, hp⟩ := h.rest t
  exact ⟨p, by simpa using phase_norm (ω := ω) h.one hp 0, hp⟩

/-- **Time from one question, without any parts.** If `M` makes something of the state that is longer than `√((K - 1) κ)`, then the state of the universe is exactly an equal sum of `K` moments that can be told apart perfectly, the energy takes every moment to the next, and at the moment `θ` the answer to the question points at `θ`. -/
theorem Asked.emerges {κ : ℝ} (h : Asked go ω Ψ M κ) (hK : K ≠ 0) (hc : (K - 1 : ℝ) * κ < ‖M Ψ‖ ^ 2) :
    Orthonormal ℂ (fun k : Fin K => instant M Ψ K (turn (2 * Real.pi * (k : ℕ) / K))) ∧
      Ψ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, instant M Ψ K (turn (2 * Real.pi * (k : ℕ) / K)) ∧
      (∀ t, ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ θ, go t (instant M Ψ K (turn θ)) = p • instant M Ψ K (turn (θ + ω * t))) ∧
      ∃ s : ℝ, (1 - 1 / K) * √(‖M Ψ‖ ^ 2 - (K - 1) * κ) ≤ s ∧ ∀ θ, ⟪instant M Ψ K (turn θ), M (instant M Ψ K (turn θ))⟫_ℂ = s * turn θ := by
  have m := moments h.one (turning h.one h.rest h.runs h.ticks) h.loose h.calm hK hc
  simp only [mark_turn] at m
  refine ⟨m.1, m.2.1, fun t => ?_, _, m.2.2.2, fun θ => m.2.2.1 _ (turn_norm θ)⟩
  obtain ⟨p, p1, hp⟩ := h.phase t
  refine ⟨p, p1, fun θ => ?_⟩
  have := follows (U := (go t).toContinuousLinearMap) (turn_norm (ω * t)) (fun v => h.ticks t v) hp K (turn θ)
  rw [turn_add]
  exact this

omit [CompleteSpace V] in
/-- The squared length of a sum of orthogonal states is the sum of the squared lengths. -/
theorem sum_sq {x : ℕ → V} (n : ℕ) (h : ∀ l < n, ∀ k < n, l ≠ k → ⟪x l, x k⟫_ℂ = 0) : ‖∑ l ∈ Finset.range n, x l‖ ^ 2 = ∑ l ∈ Finset.range n, ‖x l‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, @norm_add_sq ℂ, ih fun l hl k hk => h l (by omega) k (by omega), sum_inner, Finset.sum_eq_zero fun l hl => h l (by have := Finset.mem_range.mp hl; omega) n (by omega) (by have := Finset.mem_range.mp hl; omega)]
    simp

/-- **Exactly when a universe can show a time to some question.** Nobody has to say what the parts are to decide this. There is a question `M` that meets the condition for `K` moments if and only if there are `K + 1` states of length one, the first being the state of the universe, whose energies go down in steps of `ω`. This depends on the energy and the state alone. -/
theorem exactly (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) (runs : ω ≠ 0) (hK : K ≠ 0) :
    (∃ (M : V →L[ℂ] V) (κ : ℝ), Asked go ω Ψ M κ ∧ (K - 1 : ℝ) * κ < ‖M Ψ‖ ^ 2) ↔ ∃ r : ℕ → V, Ladder go ω Ψ (K + 1) r := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  constructor
  · rintro ⟨M, κ, h, hc⟩
    refine ⟨rung M Ψ, ladder_of one h.ticks fun l hl => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with k | k
    · exact lives one h.loose h.calm hc k
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
      subst k
      have p := lives one h.loose h.calm hc (Nat.lt_succ_self m)
      have s := keeps one h.loose h.calm m
      push_cast at hc
      have q : 0 < ‖(M ^ (m + 1)) Ψ‖ ^ 2 := lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) s
      exact lt_of_le_of_ne (norm_nonneg _) fun z => by rw [show ‖(M ^ (m + 1)) Ψ‖ = 0 from z.symm] at q; simp at q
  · rintro ⟨r, hr⟩
    -- the weight of the step from `l` to `l + 1`
    let w : ℕ → ℝ := fun l => √(1 - l / K)
    have w2 : ∀ l ≤ K, w l ^ 2 = 1 - l / K := fun l hl => Real.sq_sqrt (by
      rw [sub_nonneg, div_le_one K0]
      exact_mod_cast hl)
    have orth : ∀ l < K + 1, ∀ k < K + 1, l ≠ k → ⟪r l, r k⟫_ℂ = 0 := fun l hl k hk n => levels one rest runs hr hr hl hk n
    let M : V →L[ℂ] V := ∑ l ∈ Finset.range K, (w l : ℂ) • (innerSL ℂ (r l)).smulRight (r (l + 1))
    let L : V →L[ℂ] V := ∑ l ∈ Finset.range K, (w l : ℂ) • (innerSL ℂ (r (l + 1))).smulRight (r l)
    have hM : ∀ v, M v = ∑ l ∈ Finset.range K, ((w l : ℂ) * ⟪r l, v⟫_ℂ) • r (l + 1) := fun v => by
      simp only [M, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply, smul_smul]
    have hL : ∀ v, L v = ∑ l ∈ Finset.range K, ((w l : ℂ) * ⟪r (l + 1), v⟫_ℂ) • r l := fun v => by
      simp only [L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply, smul_smul]
    have adj : adjoint M = L := by
      symm
      rw [eq_adjoint_iff]
      intro x y
      rw [hM, hL, sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [inner_smul_left, inner_smul_right, map_mul, inner_conj_symm, Complex.conj_ofReal]
      ring
    have nM : ∀ v, ‖M v‖ ^ 2 = ∑ l ∈ Finset.range K, w l ^ 2 * ‖⟪r l, v⟫_ℂ‖ ^ 2 := fun v => by
      rw [hM, sum_sq K fun l hl k hk n => by rw [inner_smul_left, inner_smul_right, orth _ (by omega) _ (by omega) (by omega), mul_zero, mul_zero]]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [norm_smul, hr.one _ (by have := Finset.mem_range.mp hl; omega), mul_one, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have nL : ∀ v, ‖L v‖ ^ 2 = ∑ l ∈ Finset.range K, w l ^ 2 * ‖⟪r (l + 1), v⟫_ℂ‖ ^ 2 := fun v => by
      rw [hL, sum_sq K fun l hl k hk n => by rw [inner_smul_left, inner_smul_right, orth _ (by omega) _ (by omega) n, mul_zero, mul_zero]]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [norm_smul, hr.one _ (by have := Finset.mem_range.mp hl; omega), mul_one, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have bes : ∀ v, ∑ l ∈ Finset.range (K + 1), ‖⟪r l, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 := fun v => by
      have o : Orthonormal ℂ fun l : Fin (K + 1) => r l := ⟨fun l => hr.one l l.2, fun l k n => orth l l.2 k k.2 fun e => n (Fin.ext e)⟩
      have := o.sum_inner_products_le (s := Finset.univ) v
      rwa [Fin.sum_univ_eq_sum_range (fun l => ‖⟪r l, v⟫_ℂ‖ ^ 2) (K + 1)] at this
    refine ⟨M, (K : ℝ)⁻¹, ⟨one, rest, runs, ?_, fun t v => ?_, by positivity, fun Φ => ?_⟩, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [nM]
      refine le_trans ?_ (bes v)
      rw [Finset.sum_range_succ]
      refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun l hl => ?_) (by positivity)
      rw [w2 l (Finset.mem_range.mp hl).le]
      exact mul_le_of_le_one_left (by positivity) (by rw [sub_le_self_iff]; positivity)
    · obtain ⟨p, hp⟩ := rest t
      have pn : ‖p‖ = 1 := by simpa using phase_norm (ω := ω) one hp 0
      have uu : turn (ω * t) * conj (turn (ω * t)) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp
      rw [hM, hM, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      set q := p * conj (turn (ω * t)) ^ l with hq
      have qn : ‖q‖ = 1 := phase_norm one hp l
      have qq : q * conj q = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, qn]; simp
      have i : ⟪r l, go t v⟫_ℂ = q * ⟪r l, v⟫_ℂ := by
        have := (go t).inner_map_map (r l) v
        rw [hr.rate l (by omega) t p hp, inner_smul_left] at this
        rw [← this, ← mul_assoc, qq, one_mul]
      rw [i, map_smul, hr.rate (l + 1) (by omega) t p hp, smul_smul, smul_smul]
      congr 1
      rw [pow_succ]
      calc _ = (w l : ℂ) * ⟪r l, v⟫_ℂ * q := by ring
        _ = (w l : ℂ) * ⟪r l, v⟫_ℂ * q * (turn (ω * t) * conj (turn (ω * t))) := by rw [uu, mul_one]
        _ = _ := by rw [hq]; ring
    · rw [adj, nL, nM]
      have e1 : ∑ l ∈ Finset.range K, w l ^ 2 * ‖⟪r (l + 1), Φ⟫_ℂ‖ ^ 2 = ∑ l ∈ Finset.range K, w (l + 1) ^ 2 * ‖⟪r (l + 1), Φ⟫_ℂ‖ ^ 2 + (K : ℝ)⁻¹ * ∑ l ∈ Finset.range K, ‖⟪r (l + 1), Φ⟫_ℂ‖ ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl' := Finset.mem_range.mp hl
        rw [w2 l hl'.le, w2 (l + 1) hl']
        push_cast
        ring
      have e2 : ∑ l ∈ Finset.range K, w (l + 1) ^ 2 * ‖⟪r (l + 1), Φ⟫_ℂ‖ ^ 2 ≤ ∑ l ∈ Finset.range K, w l ^ 2 * ‖⟪r l, Φ⟫_ℂ‖ ^ 2 := by
        have a1 := Finset.sum_range_succ' (fun l => w l ^ 2 * ‖⟪r l, Φ⟫_ℂ‖ ^ 2) K
        have a2 := Finset.sum_range_succ (fun l => w l ^ 2 * ‖⟪r l, Φ⟫_ℂ‖ ^ 2) K
        have a3 : w K ^ 2 = 0 := by rw [w2 K le_rfl, div_self K0.ne', sub_self]
        rw [a3, zero_mul, add_zero] at a2
        have : 0 ≤ w 0 ^ 2 * ‖⟪r 0, Φ⟫_ℂ‖ ^ 2 := by positivity
        linarith
      have e3 : ∑ l ∈ Finset.range K, ‖⟪r (l + 1), Φ⟫_ℂ‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
        have a1 := Finset.sum_range_succ' (fun l => ‖⟪r l, Φ⟫_ℂ‖ ^ 2) K
        have : 0 ≤ ‖⟪r 0, Φ⟫_ℂ‖ ^ 2 := by positivity
        linarith [bes Φ]
      have := mul_le_mul_of_nonneg_left e3 (inv_nonneg.mpr K0.le)
      linarith
    · have : ‖M Ψ‖ ^ 2 = 1 := by
        rw [nM, Finset.sum_eq_single 0]
        · rw [hr.zero, inner_self_eq_norm_sq_to_K, one, w2 0 (Nat.zero_le K)]
          simp
        · intro l hl n
          rw [← hr.zero, orth l (by have := Finset.mem_range.mp hl; omega) 0 (by omega) n]
          simp
        · intro h
          exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hK)) h
      rw [this, ← div_eq_mul_inv, div_lt_one K0]
      linarith

section hands
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → V →L[ℂ] V}

/-- How much the hands disturb each other: the average, over all pairs, of how much the order matters in which one hand and the opposite of another hand act. It is zero for clocks that are separate parts. -/
noncomputable def stir (a : ι → V →L[ℂ] V) : ℝ := (∑ i, ∑ j ∈ Finset.univ.erase i, ‖a i * adjoint (a j) - adjoint (a j) * a i‖) / (Fintype.card ι : ℝ) ^ 2

theorem stir_nonneg (a : ι → V →L[ℂ] V) : 0 ≤ stir a := div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)

theorem stir_separate (h : Separate a) : stir a = 0 := by
  rw [stir, Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_, zero_div]
  rw [h i j (Finset.ne_of_mem_erase hj).symm, sub_self, norm_zero]

omit [DecidableEq ι] in
theorem back (a : ι → V →L[ℂ] V) (Φ : V) : ‖adjoint (∑ i, a i) Φ‖ ^ 2 = ∑ i, ∑ j, (⟪Φ, a i (adjoint (a j) Φ)⟫_ℂ).re := by
  rw [← @inner_self_eq_norm_sq ℂ, adjoint_inner_left]
  simp only [map_sum, ContinuousLinearMap.sum_apply, inner_sum, RCLike.re_eq_complex_re]
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
theorem forth (a : ι → V →L[ℂ] V) (Φ : V) : ‖(∑ i, a i) Φ‖ ^ 2 = ∑ i, ∑ j, (⟪Φ, adjoint (a j) (a i Φ)⟫_ℂ).re := by
  rw [← @inner_self_eq_norm_sq ℂ]
  simp only [ContinuousLinearMap.sum_apply, inner_sum, sum_inner, adjoint_inner_right, map_sum, RCLike.re_eq_complex_re]

/-- One hand costs at most one, and a pair costs what the order of the two matters. -/
theorem row (ha : ∀ i, ‖a i‖ ≤ 1) (Φ : V) (i : ι) : ∑ j, ((⟪Φ, a i (adjoint (a j) Φ)⟫_ℂ).re - (⟪Φ, adjoint (a j) (a i Φ)⟫_ℂ).re) ≤ (1 + ∑ j ∈ Finset.univ.erase i, ‖a i * adjoint (a j) - adjoint (a j) * a i‖) * ‖Φ‖ ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_mul, one_mul, Finset.sum_mul]
  refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
  · have e1 : (⟪Φ, a i (adjoint (a i) Φ)⟫_ℂ).re = ‖adjoint (a i) Φ‖ ^ 2 := by
      rw [← adjoint_inner_left]
      exact @inner_self_eq_norm_sq ℂ V _ _ _ _
    have e2 : (⟪Φ, adjoint (a i) (a i Φ)⟫_ℂ).re = ‖a i Φ‖ ^ 2 := by
      rw [adjoint_inner_right]
      exact @inner_self_eq_norm_sq ℂ V _ _ _ _
    have h : ‖adjoint (a i) Φ‖ ≤ 1 * ‖Φ‖ := (adjoint (a i)).le_of_opNorm_le (by rw [LinearIsometryEquiv.norm_map]; exact ha i) Φ
    rw [one_mul] at h
    have : ‖adjoint (a i) Φ‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by gcongr
    rw [e1, e2]
    linarith [sq_nonneg ‖a i Φ‖]
  · have e : (⟪Φ, a i (adjoint (a j) Φ)⟫_ℂ).re - (⟪Φ, adjoint (a j) (a i Φ)⟫_ℂ).re = (⟪Φ, (a i * adjoint (a j) - adjoint (a j) * a i) Φ⟫_ℂ).re := by
      rw [← Complex.sub_re, ← inner_sub_right]
      rfl
    rw [e]
    calc _ ≤ ‖⟪Φ, (a i * adjoint (a j) - adjoint (a j) * a i) Φ⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖Φ‖ * (‖a i * adjoint (a j) - adjoint (a j) * a i‖ * ‖Φ‖) := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ = _ := by ring

/-- The average hand is nearly an ordinary number if the hands disturb each other little. -/
theorem stir_calm (ha : ∀ i, ‖a i‖ ≤ 1) (Φ : V) : ‖adjoint (mean a) Φ‖ ^ 2 ≤ ‖mean a Φ‖ ^ 2 + ((Fintype.card ι : ℝ)⁻¹ + stir a) * ‖Φ‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with n | n
  · haveI := Fintype.card_eq_zero_iff.mp n
    simp [mean, stir]
  have N0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast n
  have d : ‖adjoint (∑ i, a i) Φ‖ ^ 2 - ‖(∑ i, a i) Φ‖ ^ 2 ≤ (Fintype.card ι + ∑ i, ∑ j ∈ Finset.univ.erase i, ‖a i * adjoint (a j) - adjoint (a j) * a i‖) * ‖Φ‖ ^ 2 := by
    rw [back, forth, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun i _ => row ha Φ i).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
    simp
  have m : adjoint (mean a) = (Fintype.card ι : ℂ)⁻¹ • adjoint (∑ i, a i) := by
    rw [mean, map_smulₛₗ]
    simp
  have e : ∀ x : V, ‖(Fintype.card ι : ℂ)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / (Fintype.card ι : ℝ) ^ 2 := fun x => by
    rw [norm_smul, mul_pow, norm_inv, Complex.norm_natCast, inv_pow, inv_mul_eq_div]
  rw [m, ContinuousLinearMap.smul_apply, e, mean, ContinuousLinearMap.smul_apply, e, stir, ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by positivity)]
  refine d.trans (le_of_eq ?_)
  field_simp

/-- **Time from hands that need not belong to parts.** The hands `a i` are operators of size at most one that turn at the rate `ω`. Nothing is said about parts, and the hands may disturb each other. If their average agreement is more than `(K - 1) (1 / N + stir a)`, the universe is exactly an equal sum of `K` moments that follow each other by the energy, and the average hand shows the moment. For separate parts `stir a` is zero, and this is the theorem on the emergence of time. -/
theorem emerges (one : ‖Ψ‖ = 1) (rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ) (runs : ω ≠ 0) (small : ∀ i, ‖a i‖ ≤ 1) (ticks : ∀ t i v, a i (go t v) = turn (ω * t) • go t (a i v)) (hK : K ≠ 0)
    (hc : (K - 1 : ℝ) * ((Fintype.card ι : ℝ)⁻¹ + stir a) < accord a Ψ) :
    Orthonormal ℂ (fun k : Fin K => moment a Ψ K (2 * Real.pi * (k : ℕ) / K)) ∧
      Ψ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment a Ψ K (2 * Real.pi * (k : ℕ) / K) ∧
      (∀ t, ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ θ, go t (moment a Ψ K θ) = p • moment a Ψ K (θ + ω * t)) ∧
      ∃ s : ℝ, (1 - 1 / K) * √(accord a Ψ - (K - 1) * ((Fintype.card ι : ℝ)⁻¹ + stir a)) ≤ s ∧ ∀ θ, ⟪moment a Ψ K θ, mean a (moment a Ψ K θ)⟫_ℂ = s * turn θ := by
  have h : Asked go ω Ψ (mean a) ((Fintype.card ι : ℝ)⁻¹ + stir a) :=
    ⟨one, rest, runs, mean_le a small, fun t v => by simp only [mean_apply, ticks, map_smul, map_sum, ← Finset.smul_sum]; rw [smul_comm], add_nonneg (by positivity) (stir_nonneg a), stir_calm small⟩
  have := h.emerges hK (by rwa [mean_sq])
  rwa [mean_sq] at this
end hands

section other
variable {ι : Type*} [Fintype ι] {a : ι → V →L[ℂ] V}

/-- **Whatever turns at the rate `ω` runs in step.** Let one crowd show a time. Take any other operator `X` that turns at the rate `ω`, for instance the average hand of the clocks of any other division of the universe. At every moment `θ` of the first time it points at `θ` plus one fixed angle, with one fixed length. So clocks of a second division with this rate never run away from the first time. They can have another zero point and a shorter hand, and they can point nowhere. -/
theorem in_step (h : Timeless go a ω Ψ) (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Ψ) {X : V →L[ℂ] V} (hX : ∀ t v, X (go t v) = turn (ω * t) • go t (X v)) :
    ∃ s : ℂ, ∀ θ, ⟪moment a Ψ K θ, X (moment a Ψ K θ)⟫_ℂ = s * turn θ := by
  refine ⟨⟪moment a Ψ K 0, X (moment a Ψ K 0)⟫_ℂ, fun θ => ?_⟩
  have l := h.law hK hc X 0 (θ / ω)
  rw [mul_div_cancel₀ θ h.runs, zero_add, hX, inner_smul_right, (go (θ / ω)).inner_map_map, mul_div_cancel₀ θ h.runs] at l
  rw [l, mul_comm]

/-- **The difference between two times never changes.** Let `X` and `Y` turn at the same rate, for instance the average hands of the clocks of two divisions. The comparison of the two, `X` followed by the opposite of `Y`, has the same average at every moment. -/
theorem difference (h : Timeless go a ω Ψ) (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Ψ) {X Y : V →L[ℂ] V} (hX : ∀ t v, X (go t v) = turn (ω * t) • go t (X v))
    (hY : ∀ t v, Y (go t v) = turn (ω * t) • go t (Y v)) (θ φ : ℝ) : ⟪moment a Ψ K θ, adjoint Y (X (moment a Ψ K θ))⟫_ℂ = ⟪moment a Ψ K φ, adjoint Y (X (moment a Ψ K φ))⟫_ℂ := by
  have l := h.law hK hc (adjoint Y * X) φ ((θ - φ) / ω)
  rw [mul_div_cancel₀ _ h.runs, add_sub_cancel] at l
  simp only [ContinuousLinearMap.mul_apply] at l
  have uu : conj (turn (ω * ((θ - φ) / ω))) * turn (ω * ((θ - φ) / ω)) = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp
  rw [l, adjoint_inner_right, hX, hY, inner_smul_left, inner_smul_right, ← mul_assoc, uu, one_mul, (go _).inner_map_map, adjoint_inner_right]

omit [CompleteSpace V] in
/-- Something that nearly commutes with the average hand and does little to the state does little to every step. -/
theorem steps_small {M X : V →L[ℂ] V} (hM : ‖M‖ ≤ 1) (one : ‖Ψ‖ = 1) {ε : ℝ} (hε : ‖X * M - M * X‖ ≤ ε) (l : ℕ) : ‖X ((M ^ l) Ψ)‖ ≤ ‖X Ψ‖ + l * ε := by
  induction l with
  | zero => simp
  | succ l ih =>
    have s : (M ^ (l + 1)) Ψ = M ((M ^ l) Ψ) := by rw [pow_succ']; rfl
    have p : ‖(M ^ l) Ψ‖ ≤ 1 := by
      clear ih s
      induction l with
      | zero => simp [one]
      | succ l ih =>
        rw [show (M ^ (l + 1)) Ψ = M ((M ^ l) Ψ) by rw [pow_succ']; rfl]
        exact ((M.le_of_opNorm_le hM _).trans_eq (one_mul _)).trans ih
    have e : X (M ((M ^ l) Ψ)) = (X * M - M * X) ((M ^ l) Ψ) + M (X ((M ^ l) Ψ)) := by simp
    have ε0 : 0 ≤ ε := (norm_nonneg _).trans hε
    rw [s, e]
    calc _ ≤ ‖(X * M - M * X) ((M ^ l) Ψ)‖ + ‖M (X ((M ^ l) Ψ))‖ := norm_add_le _ _
      _ ≤ ε * 1 + 1 * (‖X Ψ‖ + l * ε) := by
        refine add_le_add ((ContinuousLinearMap.le_of_opNorm_le _ hε _).trans (by gcongr)) ((M.le_of_opNorm_le hM _).trans ?_)
        gcongr
      _ = _ := by push_cast; ring

/-- **What does little to the state does little to every moment.** Let one crowd show `K` moments, and let `X` be anything that turns at the rate `ω` and that commutes with the average hand up to `ε`. Then at every moment `X` makes something of a length of at most `(‖X Ψ‖ + K ε) / √(b ^ K)`, where `b` is the amount by which the agreement of the crowd exceeds what is needed. -/
theorem faint (h : Timeless go a ω Ψ) (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Ψ) {X : V →L[ℂ] V} (hX : ∀ t v, X (go t v) = turn (ω * t) • go t (X v)) {ε : ℝ}
    (comm : ‖X * mean a - mean a * X‖ ≤ ε) (θ : ℝ) : ‖X (moment a Ψ K θ)‖ ≤ (‖X Ψ‖ + K * ε) / √((accord a Ψ - (K - 1) / Fintype.card ι) ^ K) := by
  set b := accord a Ψ - (K - 1) / Fintype.card ι with hb
  have b0 : 0 < b := by linarith
  have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have b1 : b ≤ 1 := by
    have := accord_le a h.small h.one
    have : (0 : ℝ) ≤ (K - 1) / Fintype.card ι := div_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  have B0 : 0 < √(b ^ K) := Real.sqrt_pos.mpr (pow_pos b0 K)
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans comm
  have calm := mean_calm a h.small h.separate
  have hc' : (K - 1 : ℝ) * (Fintype.card ι : ℝ)⁻¹ < ‖mean a Ψ‖ ^ 2 := by rwa [mean_sq, ← div_eq_mul_inv]
  have lad := ladder h hc
  have rate : ∀ l < K, ∀ t (p : ℂ), go t Ψ = p • Ψ → go t (X (rung (mean a) Ψ l)) = (p * conj (turn (ω * t)) ^ (l + 1)) • X (rung (mean a) Ψ l) := fun l hl t p hp => by
    have uu : conj (turn (ω * t)) * turn (ω * t) = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp
    have : go t (X (rung (mean a) Ψ l)) = conj (turn (ω * t)) • X (go t (rung (mean a) Ψ l)) := by rw [hX, smul_smul, uu, one_smul]
    rw [this, lad.rate l hl t p hp, map_smul, smul_smul]
    congr 1
    ring
  have low : ∀ l < K, √(b ^ K) ≤ ‖(mean a ^ l) Ψ‖ := fun l hl => by
    rw [Real.sqrt_le_left (norm_nonneg _)]
    have := Roughly.lasting h.one (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι))) calm hc' hl
    rw [mean_sq, ← div_eq_mul_inv] at this
    exact (pow_le_pow_of_le_one b0.le b1 hl.le).trans this
  set e := (‖X Ψ‖ + K * ε) / √(b ^ K) with he
  have each : ∀ l < K, ‖X (rung (mean a) Ψ l)‖ ≤ e := fun l hl => by
    have p : 0 < ‖(mean a ^ l) Ψ‖ := B0.trans_le (low l hl)
    rw [rung, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    have s := steps_small (mean_le a h.small) h.one comm l
    have : (l : ℝ) ≤ K := by exact_mod_cast hl.le
    have l' := low l hl
    rw [he]
    gcongr
    exact s.trans (by gcongr)
  have e0 : 0 ≤ e := by positivity
  refine le_of_sq_le_sq ?_ e0
  have K0 : (0 : ℝ) < K := by linarith
  have form : X (moment a Ψ K θ) = (((√K)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.range K, conj (turn θ) ^ l • X (rung (mean a) Ψ l) := by
    rw [moment, instant, map_smul, map_sum]
    simp only [map_smul]
  rw [form, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt K0.le, sum_sq K fun l hl k hk n => by
    rw [inner_smul_left, inner_smul_right, steps h.one h.rest h.runs (rate l hl) (rate k hk) (by omega), mul_zero, mul_zero]]
  calc _ ≤ (K : ℝ)⁻¹ * ∑ _l ∈ Finset.range K, e ^ 2 := by
        gcongr with l hl
        rw [norm_smul, norm_pow, RCLike.norm_conj, turn_norm, one_pow, one_mul]
        exact each l (Finset.mem_range.mp hl)
    _ = e ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ K0.ne']

/-- **Two crowds that agree with each other show the same time at every moment.** Let one crowd show `K` moments, and let `B` be the average hand of a second crowd, from any division. At every moment the second hand is `z` times the first, up to `(‖B Ψ - z M Ψ‖ + K ε) / √(b ^ K)`. Here `ε` says how much it matters in which order the two hands act. -/
theorem both (h : Timeless go a ω Ψ) (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Ψ) {B : V →L[ℂ] V} (hB : ∀ t v, B (go t v) = turn (ω * t) • go t (B v)) (z : ℂ) {ε : ℝ}
    (hε : ‖B * mean a - mean a * B‖ ≤ ε) (θ : ℝ) :
    ‖B (moment a Ψ K θ) - z • mean a (moment a Ψ K θ)‖ ≤ (‖B Ψ - z • mean a Ψ‖ + K * ε) / √((accord a Ψ - (K - 1) / Fintype.card ι) ^ K) := by
  refine faint h hK hc (X := B - z • mean a) (fun t v => ?_) ?_ θ
  · show B (go t v) - z • mean a (go t v) = turn (ω * t) • go t (B v - z • mean a v)
    rw [hB, h.mean_ticks, map_sub, map_smul, smul_sub, smul_comm z]
  · have : (B - z • mean a) * mean a - mean a * (B - z • mean a) = B * mean a - mean a * B := by
      rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
      abel
    rwa [this]

/-- **Any two groups of clocks show the same time at every moment.** All hands commute, and all pairs of different clocks agree equally well. Two groups of `m` clocks each, chosen in any way without overlap, differ at every moment by at most `√(2 / m) / √(b ^ K)`. -/
theorem groups (h : Timeless go a ω Ψ) (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Ψ) (free : ∀ i j, a i * a j = a j * a i) {c : ℝ} (hc0 : 0 ≤ c) (alike : ∀ i j, i ≠ j → ⟪a i Ψ, a j Ψ⟫_ℂ = c)
    {A B : Finset ι} (hAB : Disjoint A B) {m : ℕ} (hm : 0 < m) (hA : A.card = m) (hB : B.card = m) (θ : ℝ) :
    ‖group a A (moment a Ψ K θ) - group a B (moment a Ψ K θ)‖ ≤ √(2 / m) / √((accord a Ψ - (K - 1) / Fintype.card ι) ^ K) := by
  have g : ∀ (C : Finset ι) t v, group a C (go t v) = turn (ω * t) • go t (group a C v) := fun C t v => by
    simp only [group, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, h.ticks, map_smul, map_sum, ← Finset.smul_sum]
    rw [smul_comm]
  have f : ∀ C : Finset ι, group a C * mean a = mean a * group a C := fun C => by
    have : (∑ i ∈ C, a i) * ∑ j, a j = (∑ j, a j) * ∑ i ∈ C, a i := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => free _ _
    rw [group, mean, smul_mul_smul_comm, smul_mul_smul_comm, this, mul_comm]
  have := faint h hK hc (X := group a A - group a B) (ε := 0) (fun t v => ?_) (le_of_eq ?_) θ
  · refine this.trans ?_
    rw [mul_zero, add_zero]
    gcongr
    exact Real.le_sqrt_of_sq_le (observers a h.small h.one hc0 alike hAB hm hA hB)
  · show group a A (go t v) - group a B (go t v) = turn (ω * t) • go t (group a A v - group a B v)
    rw [g, g, map_sub, smul_sub]
  · rw [sub_mul, mul_sub, f, f, sub_self, norm_zero]

omit [CompleteSpace V] in
theorem scaled (c d : ℂ) (S T : V →L[ℂ] V) : (c • S) * (d • T) - (d • T) * (c • S) = (c * d) • (S * T - T * S) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm d c, smul_sub]

omit [CompleteSpace V] in
theorem commutator_small {S T : V →L[ℂ] V} (hS : ‖S‖ ≤ 1) (hT : ‖T‖ ≤ 1) : ‖S * T - T * S‖ ≤ 2 := by
  have h1 : ‖S * T‖ ≤ 1 := (norm_mul_le S T).trans (mul_le_one₀ hS (norm_nonneg T) hT)
  have h2 : ‖T * S‖ ≤ 1 := (norm_mul_le T S).trans (mul_le_one₀ hT (norm_nonneg S) hS)
  exact (norm_sub_le _ _).trans (by linarith)

omit [CompleteSpace V] in
/-- **Crowds that share few parts nearly commute.** If all pairs of a hand of one crowd and a hand of the other commute, up to `x` pairs, the two average hands commute up to `2 x / (N N')`. So it matters little how small parts are grouped into clocks. -/
theorem overlap {ι' : Type*} [Fintype ι'] {b : ι' → V →L[ℂ] V} (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) (P : Finset (ι' × ι)) (hP : ∀ j i, (j, i) ∉ P → b j * a i = a i * b j) :
    ‖mean b * mean a - mean a * mean b‖ ≤ 2 * P.card / (Fintype.card ι * Fintype.card ι') := by
  have f : ∑ x ∈ P, (b x.1 * a x.2 - a x.2 * b x.1) = (∑ j, b j) * (∑ i, a i) - (∑ i, a i) * ∑ j, b j := by
    rw [Finset.sum_subset (Finset.subset_univ P) fun x _ hx => by rw [hP x.1 x.2 hx, sub_self], Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have s : ‖∑ x ∈ P, (b x.1 * a x.2 - a x.2 * b x.1)‖ ≤ 2 * P.card := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun x _ => ?_).trans (by simp [mul_comm]))
    exact commutator_small (hb _) (ha _)
  rw [f] at s
  rw [mean, mean, scaled, norm_smul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left s (by positivity)).trans (le_of_eq ?_)
  rw [← mul_inv, inv_mul_eq_div, mul_comm (Fintype.card ι' : ℝ)]

end other

#print axioms Asked.phase
#print axioms Asked.emerges
#print axioms sum_sq
#print axioms exactly
#print axioms stir_nonneg
#print axioms stir_separate
#print axioms back
#print axioms forth
#print axioms row
#print axioms stir_calm
#print axioms emerges
#print axioms in_step
#print axioms difference
#print axioms steps_small
#print axioms faint
#print axioms both
#print axioms groups
#print axioms scaled
#print axioms commutator_small
#print axioms overlap
end Partless
