import Allstrong
import Manylaid

/- **There are states that never change in which every one of many waves is strong.** `Allstrong.box_state` is put into the words of the study: the light has any waves, and the matter acts on those of a finite set `s` through the lowering operators of the field (`glow`). The strength of a wave `k` in a state `Φ` is the mean of `dim k (N k)`, the root of the number of quanta in units of `N k`, where numbers above `N k` count as `N k`.

There are two results. First, the units `N k` are such that the energies `f k * N k` differ at most by a factor `q`. Then there is a state in which every wave of `s` has at least a strength (`low`) that depends only on `q`, on the number of the waves, and on the chosen error `ε`, and in which, with a chance of more than `1 - ε`, no wave has more than `N k` quanta (`all_strong`). So in this part of the state the interaction is the one of true light. The strength falls about like one over the root of the number of waves. This is so because the energy is shared: `N k` is a unit that is also a limit. Second, if nothing is asked about the largest number of quanta, every wave can have nearly the largest strength one, for any units (`any_units`). In that state there can be far more quanta than `N k`, and there the interaction no longer grows with the number of quanta. -/
namespace Strongwaves
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap MeasureTheory
open OneTime Inlight Stored Waveclocks Allstrong Manylaid
open Truecounts (dim dim_at root root_nonneg root_norm)
open Truelight (glow)

variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [Countable κ] [InnerProductSpace ℂ W] in
/-- What is likely only gets more likely for more patterns. -/
theorem chance_mono {A B : Set (κ →₀ ℕ)} (h : A ⊆ B) (v : Field κ W) : chance A v ≤ chance B v :=
  setIntegral_mono_set (Lp.memLp v).norm.integrable_sq.integrableOn (Filter.Eventually.of_forall fun _ => sq_nonneg _) h.eventuallyLE

/-- If a wave has at least the strength `r` in all patterns of `A`, then its mean strength is at least `r` times the chance of `A`. -/
theorem dim_low {A : Set (κ →₀ ℕ)} {k : κ} {M : ℕ} {r : ℝ} (h : ∀ n ∈ A, r ≤ root M (n k)) (v : Field κ W) : r * chance A v ≤ (⟪v, dim k M v⟫_ℂ).re := by
  have i : Integrable (fun n => ‖v n‖ ^ 2) (Measure.count : Measure (κ →₀ ℕ)) := (Lp.memLp v).norm.integrable_sq
  have e : ⟪v, dim k M v⟫_ℂ = ((∫ n, root M (n k) * ‖v n‖ ^ 2 ∂Measure.count : ℝ) : ℂ) := by
    rw [L2.inner_def]
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := fun n => root M (n k) * ‖v n‖ ^ 2))
    refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
    simp only [dim_at, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have j : Integrable (fun n => root M (n k) * ‖v n‖ ^ 2) (Measure.count : Measure (κ →₀ ℕ)) := i.mono StronglyMeasurable.of_discrete.aestronglyMeasurable (Filter.Eventually.of_forall fun n => by
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_of_nonneg (root_nonneg _ _)]
    exact Truecounts.root_le_one _ _)
  rw [e, Complex.ofReal_re, chance, ← integral_const_mul]
  refine (setIntegral_mono_on (i.const_mul r).integrableOn j.integrableOn MeasurableSet.of_discrete fun n hn => mul_le_mul_of_nonneg_right (h n hn) (sq_nonneg _)).trans ?_
  exact setIntegral_le_integral j (Filter.Eventually.of_forall fun n => mul_nonneg (root_nonneg _ _) (sq_nonneg _))

/-- The strength of `n` quanta, if `n` is at least the share `x` of the unit. -/
theorem root_low {M n : ℕ} (M0 : M ≠ 0) {x : ℝ} (x1 : x ≤ 1) (h : x * M ≤ n) : √x ≤ root M n := by
  have M1 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero M0
  refine Real.sqrt_le_sqrt ((le_div_iff₀ M1).mpr ?_)
  rw [Nat.cast_min]
  exact le_min h (mul_le_of_le_one_left M1.le x1)

variable [CompleteSpace W]

/-- The interaction is not stronger than the sum of its parts. -/
theorem glow_le (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (v : Field κ W) : ‖glow g N s v‖ ≤ 2 * (∑ k ∈ s, ‖g k‖) * ‖v‖ := by
  rw [glow_sum, ContinuousLinearMap.sum_apply, Finset.mul_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => Inquanta.glow_small (g k) N k v)

variable [FiniteDimensional ℂ W] [Nontrivial W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {g : κ → W →L[ℂ] W} {N : κ → ℕ} {s : Finset κ} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W}

/-- **Every wave has quanta, all at once.** The matter has finitely many levels and acts on the waves of `s` by any `g k`. The waves of `s` have any positive frequencies. The other waves can be anything. Then for each energy `X` above twice the sum of all `‖g k‖`, each `m ≥ 2`, and each `ρ` below `(1 - 2 / m) (1 - 2 ∑ ‖g k‖ / X) ^ 2`, there is a state of length one that only turns, with one energy `E`. In it the waves that are not in `s` are empty, and with a chance of more than `ρ` all waves of `s` have numbers of quanta as in `Allstrong.Among`. The units `N k` play no role for this. -/
theorem waves_state (pos : ∀ k ∈ s, 0 < f k) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (hU : Evolves (law f R) U fun _ => glow g N s) {X m ρ : ℝ} (X0 : 0 < X) (big : 2 * ∑ k ∈ s, ‖g k‖ < X) (m2 : 2 ≤ m) (ρ0 : 0 ≤ ρ) (hρ : ρ < (1 - 2 / m) * (1 - 2 * (∑ k ∈ s, ‖g k‖) / X) ^ 2) :
    ∃ (E : ℝ) (Φ : Field κ W), ‖Φ‖ = 1 ∧ (∀ t, U t Φ = turn (-E * t) • Φ) ∧ (∀ n, Φ n ≠ 0 → ∀ i, i ∉ s → n i = 0) ∧ ρ < chance (Among s f X m) Φ := by
  obtain ⟨U', hU', -⟩ := Lawstands.true_law (f := fun k : s => f k) cont (fun k : s => g k) (fun k => N k) Finset.univ
  have e := Finset.sum_coe_sort s fun k => ‖g k‖
  obtain ⟨E, v, one, rest, much⟩ := box_state (fun k : s => pos k k.2) cont group hU' (C := 2 * ∑ k ∈ s, ‖g k‖) (fun v => (glow_le _ _ _ v).trans_eq (by rw [e])) X0 big m2 ρ0 hρ
  refine ⟨E, lay s v, (lay_one v).trans one, fun t => ?_, lay_empty v, ?_⟩
  · have := more_rests (e := 0) (fun t q => by simp [turn]) hU' hU rest t
    rwa [add_zero] at this
  · rw [lay_chance]
    refine much.trans_eq (congrArg (fun A => chance A v) (Set.ext fun n => ?_))
    simp only [Among, Set.mem_preimage, Set.mem_setOf_eq, Finset.mem_univ, true_implies, Finset.card_univ, Fintype.card_coe]
    exact ⟨fun h k hk => by have := h ⟨k, hk⟩; rwa [← there_at n ⟨k, hk⟩] at this, fun h k => by have := h k k.2; rwa [there_at] at this⟩

/-- **The part of the unit that every wave has at least.** The energies of the units differ at most by the factor `q`, there are `d` waves, and `ε` is the chance that is left out. -/
noncomputable def part (q : ℝ) (d : ℕ) (ε : ℝ) : ℝ := ε / (16 * q * d * Real.log (8 * d / ε))

/-- **The strength that every wave has at least.** -/
noncomputable def low (q : ℝ) (d : ℕ) (ε : ℝ) : ℝ := (1 - ε) * √(part q d ε)

theorem log_large {d : ℕ} (d0 : d ≠ 0) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) : 1 ≤ Real.log (8 * d / ε) := by
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr d0
  have h : (8 : ℝ) ≤ 8 * d / ε := by rw [le_div_iff₀ e0]; nlinarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have a := Real.add_one_le_exp (-(1 / 2))
  have b : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; simp
  have c : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  have p := Real.exp_pos (1 / 2)
  have x : Real.exp (1 / 2) ≤ 2 := by nlinarith
  rw [c]
  nlinarith

theorem part_pos {q ε : ℝ} {d : ℕ} (q0 : 0 < q) (d0 : d ≠ 0) (e0 : 0 < ε) (e1 : ε < 1) : 0 < part q d ε := by
  have := log_large d0 e0 e1
  have d1 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero d0
  unfold part
  positivity

theorem low_pos {q ε : ℝ} {d : ℕ} (q0 : 0 < q) (d0 : d ≠ 0) (e0 : 0 < ε) (e1 : ε < 1) : 0 < low q d ε := mul_pos (by linarith) (Real.sqrt_pos.mpr (part_pos q0 d0 e0 e1))

/-- Numbers: the two losses together are less than `ε`. -/
theorem loss {ε y : ℝ} (e0 : 0 < ε) (e1 : ε < 1) (y1 : y ≤ ε / 8) : 1 - ε < (1 - 2 / (8 / ε)) * (1 - y) ^ 2 := by
  have h : 2 / (8 / ε) = ε / 4 := by field_simp; norm_num
  have h2 : (1 - ε / 8) ^ 2 ≤ (1 - y) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [h]
  nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - ε / 4 by linarith), sq_nonneg ε]

/-- **A state that never changes in which every wave of `s` is strong.** The matter has finitely many levels and any interactions `g k` with the finitely many waves of `s`, whose frequencies are any positive numbers. `ε` is any number between zero and one. The units `N k` are such that `F ≤ f k * N k ≤ q * F` for all waves of `s`, and the energy `F` is large: it is at least `(8 / ε) log (8 d / ε)` times twice the sum of all `‖g k‖`, and the same times `d` times each frequency, where `d` is the number of the waves of `s`. Then there is a state `Φ` of length one that only turns, in which

* every wave `k` of `s` has at least the strength `low q d ε`,
* with a chance of more than `1 - ε` every wave `k` of `s` has at least `part q d ε * N k` and at most `N k` quanta, for all these waves at once,
* the other waves are empty. -/
theorem all_strong (pos : ∀ k ∈ s, 0 < f k) (s0 : s.Nonempty) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (hU : Evolves (law f R) U fun _ => glow g N s) {ε q F : ℝ} (e0 : 0 < ε) (e1 : ε < 1) (q1 : 1 ≤ q) (F0 : 0 < F) (units : ∀ k ∈ s, F ≤ f k * N k ∧ f k * N k ≤ q * F)
    (large : 8 / ε * Real.log (8 * s.card / ε) * (2 * ∑ k ∈ s, ‖g k‖) ≤ F) (large' : ∀ k ∈ s, 8 / ε * Real.log (8 * s.card / ε) * (s.card * f k) ≤ F) :
    ∃ (E : ℝ) (Φ : Field κ W), ‖Φ‖ = 1 ∧ (∀ t, U t Φ = turn (-E * t) • Φ) ∧ (∀ k ∈ s, low q s.card ε ≤ (⟪Φ, dim k (N k) Φ⟫_ℂ).re) ∧ 1 - ε < chance {n | ∀ k ∈ s, part q s.card ε * N k ≤ n k ∧ n k ≤ N k} Φ ∧ ∀ n, Φ n ≠ 0 → ∀ i, i ∉ s → n i = 0 := by
  have d0 : s.card ≠ 0 := Finset.card_ne_zero.mpr s0
  have d1 : (0 : ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero d0
  have L1 := log_large d0 e0 e1
  set L := Real.log (8 * s.card / ε) with hL
  have L0 : 0 < L := by linarith
  have X0 : 0 < F / L := by positivity
  set X := F / L with hX
  have FX : F = X * L := by rw [hX]; field_simp
  have G0 : 0 ≤ 2 * ∑ k ∈ s, ‖g k‖ := by positivity
  have b1 : 2 * ∑ k ∈ s, ‖g k‖ ≤ ε / 8 * X := by
    rw [FX] at large
    have := le_of_mul_le_mul_right (show 8 / ε * (2 * ∑ k ∈ s, ‖g k‖) * L ≤ X * L by linarith) L0
    rw [div_mul_eq_mul_div, div_le_iff₀ e0] at this
    linarith
  have b2 : ∀ k ∈ s, s.card * f k ≤ ε / 8 * X := fun k hk => by
    have large' := large' k hk
    rw [FX] at large'
    have := le_of_mul_le_mul_right (show 8 / ε * (s.card * f k) * L ≤ X * L by linarith) L0
    rw [div_mul_eq_mul_div, div_le_iff₀ e0] at this
    linarith
  have mL : 8 / ε * s.card = 8 * s.card / ε := by ring
  obtain ⟨E, Φ, one, rest, empty, much⟩ := waves_state pos cont group hU X0 (m := 8 / ε) (ρ := 1 - ε) (by nlinarith) (by rw [le_div_iff₀ e0]; linarith) (by linarith) (loss e0 e1 ((div_le_iff₀ X0).mpr b1))
  have N0 : ∀ k ∈ s, N k ≠ 0 := fun k hk z => by
    have u1 := (units k hk).1
    rw [z, Nat.cast_zero, mul_zero] at u1
    linarith
  have x1 : part q s.card ε ≤ 1 := by
    have d2 : (1 : ℝ) ≤ s.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr d0
    rw [part, ← hL, div_le_one (by positivity)]
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le q1 d2) L1
    linarith
  have sub : Among s f X (8 / ε) ⊆ {n | ∀ k ∈ s, part q s.card ε * N k ≤ n k ∧ n k ≤ N k} := fun n hn k hk => by
    have fk := pos k hk
    obtain ⟨u1, u2⟩ := units k hk
    refine ⟨le_trans ?_ (show ((⌊X / (8 / ε * s.card * f k)⌋₊ : ℕ) : ℝ) ≤ n k by exact_mod_cast (hn k hk).1), (hn k hk).2.trans ?_⟩
    · have y1 : 1 ≤ X / (8 / ε * s.card * f k) := by
        rw [one_le_div (by positivity), mul_assoc, div_mul_eq_mul_div, div_le_iff₀ e0]
        linarith [b2 k hk]
      -- the whole number is at least one half
      have y2 : X / (8 / ε * s.card * f k) / 2 ≤ (⌊X / (8 / ε * s.card * f k)⌋₊ : ℕ) := by
        have a1 := Nat.lt_floor_add_one (X / (8 / ε * s.card * f k))
        have a2 : (1 : ℝ) ≤ (⌊X / (8 / ε * s.card * f k)⌋₊ : ℕ) := by exact_mod_cast Nat.le_floor (by exact_mod_cast y1)
        linarith
      refine le_trans ?_ y2
      rw [show X / (8 / ε * s.card * f k) / 2 = X * ε / (16 * s.card * f k) by field_simp; ring, part, ← hL, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have k1 := mul_le_mul_of_nonneg_left u2 (show 0 ≤ ε * (16 * s.card) by positivity)
      rw [FX] at k1
      linarith
    · rw [mL]
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ fk, ← FX]
      linarith
  have most := much.trans_le (chance_mono sub Φ)
  refine ⟨E, Φ, one, rest, fun k hk => ?_, most, empty⟩
  refine le_trans ?_ (dim_low (A := {n | ∀ k ∈ s, part q s.card ε * N k ≤ n k ∧ n k ≤ N k}) (fun n hn => root_low (N0 k hk) x1 (hn k hk).1) Φ)
  rw [low, mul_comm]
  exact mul_le_mul_of_nonneg_left most.le (Real.sqrt_nonneg _)

/-- **For any units, every wave can have nearly the largest strength at once.** The units `N k` are any numbers except zero, and `σ` is any number below one. Then there is a state of length one that only turns, in which every wave of `s` has at least the strength `σ`. No bound for the numbers of quanta is claimed. They can be much larger than `N k`, and the interaction `glow` does not grow above `N k` quanta. -/
theorem any_units (pos : ∀ k ∈ s, 0 < f k) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (hU : Evolves (law f R) U fun _ => glow g N s) (N0 : ∀ k ∈ s, N k ≠ 0) {σ : ℝ} (s1 : σ < 1) :
    ∃ (E : ℝ) (Φ : Field κ W), ‖Φ‖ = 1 ∧ (∀ t, U t Φ = turn (-E * t) • Φ) ∧ (∀ k ∈ s, σ ≤ (⟪Φ, dim k (N k) Φ⟫_ℂ).re) ∧ ∀ n, Φ n ≠ 0 → ∀ i, i ∉ s → n i = 0 := by
  obtain ⟨ε, e0, e1, se⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ σ ≤ 1 - ε := ⟨min (1 - σ) (1 / 2), lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num), by linarith [min_le_left (1 - σ) (1 / 2)]⟩
  have G0 : 0 ≤ 2 * ∑ k ∈ s, ‖g k‖ := by positivity
  set Y := ∑ k ∈ s, 8 / ε * s.card * f k * N k with hY
  have part0 : ∀ k ∈ s, 0 ≤ 8 / ε * s.card * f k * N k := fun k hk => by have := pos k hk; positivity
  have Y0 : 0 ≤ Y := Finset.sum_nonneg part0
  set X := 8 / ε * (2 * ∑ k ∈ s, ‖g k‖) + Y + 1 with hX
  have a0 : 0 ≤ 8 / ε * (2 * ∑ k ∈ s, ‖g k‖) := by positivity
  have X0 : 0 < X := by linarith
  have b1 : 2 * ∑ k ∈ s, ‖g k‖ ≤ ε / 8 * X := by
    have : 8 / ε * (2 * ∑ k ∈ s, ‖g k‖) ≤ X := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ e0] at this
    linarith
  obtain ⟨E, Φ, one, rest, empty, much⟩ := waves_state pos cont group hU X0 (m := 8 / ε) (ρ := 1 - ε) (by nlinarith) (by rw [le_div_iff₀ e0]; linarith) (by linarith) (loss e0 e1 ((div_le_iff₀ X0).mpr b1))
  refine ⟨E, Φ, one, rest, fun k hk => ?_, empty⟩
  have fk := pos k hk
  have d1 : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr ⟨k, hk⟩
  have r : ∀ n ∈ Among s f X (8 / ε), 1 ≤ root (N k) (n k) := fun n hn => by
    have h := root_low (n := n k) (N0 k hk) (x := 1) le_rfl (by
      rw [one_mul]
      refine Nat.cast_le.mpr (le_trans (Nat.le_floor ?_) (hn k hk).1)
      rw [le_div_iff₀ (by positivity)]
      linarith [Finset.single_le_sum part0 hk])
    rwa [Real.sqrt_one] at h
  have last := dim_low r Φ
  linarith

#print axioms chance_mono
#print axioms dim_low
#print axioms root_low
#print axioms glow_le
#print axioms waves_state
#print axioms log_large
#print axioms part_pos
#print axioms low_pos
#print axioms loss
#print axioms all_strong
#print axioms any_units
end Strongwaves
