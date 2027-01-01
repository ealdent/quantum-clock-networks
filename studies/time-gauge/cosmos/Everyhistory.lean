import Historywave

/- **Every state without time contains every history, and along each one time passes.**

Take any solution `Ψ` of the equation without time, with any number of heavy variables. Take any history of these variables that obeys Hamilton's equations.

**What is proved** (`every_history`). The answer of the state along this history (`told`) follows Schrödinger's equation with the energy that the content has on this history. The error has two parts.

- `C / √K` times the neighbours of the answer (`near`). These are the answers of the state for packets that are displaced by about their own width, in place or in motion.
- `C / √K ^ (n + 1)` times the weight of the whole state near the place. The number `n` can be as large as one wants. For typical states with `N` heavy variables it has to be at least `(N - 1) / 2`, or this part is larger than the answer.

`C` depends on the history and not on the state or on `K`. So the state does not have to be chosen, and it does not have to be a quick wave. One state contains many histories, and each has a content of its own.

`every_history_short` is the form with the weight alone. It asks less of the potential. But with three or more heavy variables most of the weight can belong to waves that are at the right place and move in another way, and then the short form says nothing. The long form does not have this fault if `n` is large enough.

What this does not show. The theorem does not choose a history and does not say how likely one is. If the answer is zero at one moment it stays about zero. The number `C` contains the energies of the content, so the energies that are watched have to lie far below the Planck energy, and an energy that is common to all states of the content has to be counted in `V`. If the universe is chaotic, `C` grows quickly with the length of the history. That the parameter `s` is the time of relativity is shown in `Fieldtime`. -/
namespace Everyhistory
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The neighbours of an answer.** The state is seen through the packet times some distances from the history, each measured in widths `1 / √K` of the packet. No distance at all gives the answer itself. These are the parts of the state that are near the history both in place and in motion. -/
noncomputable def near (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (Ψ : (ι → ℝ) → W) (s : ℝ) {j : ℕ} (r : Fin j → ι) : W :=
  ∫ q, (((∏ k, √K * (q - q₀ s) (r k) : ℝ) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q

omit [DecidableEq ι] in
theorem near_told (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (Ψ : (ι → ℝ) → W) (s : ℝ) (r : Fin 0 → ι) : near K R q₀ p M c A Ψ s r = told K R q₀ p M c A Ψ s := by
  simp [near, told]

omit [DecidableEq ι] in
/-- Each distance in a neighbour counts as `√K`. -/
theorem near_power {K : ℝ} (K0 : 0 < K) (R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (Ψ : (ι → ℝ) → W) (s : ℝ) {j : ℕ} (r : Fin j → ι) :
    ‖∫ q, (((∏ k, (q - q₀ s) (r k) : ℝ) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q‖ = ‖near K R q₀ p M c A Ψ s r‖ / √K ^ j := by
  have rK := Real.sqrt_pos.mpr K0
  have e : near K R q₀ p M c A Ψ s r = ((√K ^ j : ℝ) : ℂ) • ∫ q, (((∏ k, (q - q₀ s) (r k) : ℝ) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q := by
    rw [near, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    beta_reduce
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul, Complex.ofReal_mul, mul_assoc]
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp

/-- The slopes up to some order give something continuous. -/
theorem given_cont {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (q : E) (m : ℕ) : Continuous (given G q m) := by
  unfold given
  exact continuous_finset_sum _ fun j _ => ((iteratedFDeriv ℝ j G q).cont.comp (continuous_pi fun _ => continuous_id)).const_smul _

omit [DecidableEq ι] in
/-- One number that bounds the slopes of all orders up to `n` along a history. -/
theorem slopes_bounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : (ι → ℝ) → F} {n : ℕ} (smooth : ContDiff ℝ (n + 1 : ℕ) G) {T : ℝ} {q₀ : ℝ → ι → ℝ} (cq : ContinuousOn q₀ (Icc 0 T)) :
    ∃ D : ℕ → ℝ, (∀ j, 0 ≤ D j) ∧ ∀ j ≤ n, ∀ s ∈ Icc 0 T, ‖iteratedFDeriv ℝ j G (q₀ s)‖ ≤ D j := by
  have one : ∀ j : ℕ, ∃ D, 0 ≤ D ∧ (j ≤ n → ∀ s ∈ Icc 0 T, ‖iteratedFDeriv ℝ j G (q₀ s)‖ ≤ D) := fun j => by
    by_cases h : j ≤ n
    · have c : Continuous (iteratedFDeriv ℝ j G) := smooth.continuous_iteratedFDeriv (by exact_mod_cast (by omega : j ≤ n + 1))
      obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (c.comp_continuousOn cq)
      exact ⟨|D|, abs_nonneg D, fun _ s hs => (hD s hs).trans (le_abs_self D)⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  choose D D0 hD using one
  exact ⟨D, D0, hD⟩

omit [DecidableEq ι] in
/-- The packet at one moment is continuous. -/
theorem packet_cont (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (s : ℝ) : Continuous fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q) := by
  simp only [mirror]
  exact (wave_cont K R).comp (by fun_prop : Continuous fun q : ι → ℝ => ((starRingEnd ℂ) (c s), A s, p s, (fun i j => (starRingEnd ℂ) (M s i j)), q - q₀ s))

omit [DecidableEq ι] in
/-- Outside the cut there is nothing. -/
theorem packet_out {R : ℝ} (R0 : 0 < R) (K : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (s : ℝ) {q : ι → ℝ} (out : R ^ 2 < far (q - q₀ s)) : (starRingEnd ℂ) (packet K R q₀ p M c A s q) = 0 := by
  rw [mirror, wave, (cut_far R0 out.le).1]
  simp

omit [DecidableEq ι] in
/-- The bounded set outside of which the packet is zero at one moment. -/
theorem ball_far (R : ℝ) (z : ι → ℝ) {q : ι → ℝ} (hq : q ∉ Metric.closedBall z |R|) : R ^ 2 < far (q - z) := by
  refine not_le.mp fun h => hq ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_le_far _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h)

omit [DecidableEq ι] [InnerProductSpace ℂ W] in
theorem weight_cont (K : ℝ) (q₀ : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) (s : ℝ) : Continuous fun q : ι → ℝ => ‖c s‖ * Real.exp (-(K / 4 * hold (M s) (q - q₀ s))) * ‖Ψ q‖ := by
  unfold hold
  fun_prop

omit [DecidableEq ι] [InnerProductSpace ℂ W] in
theorem weight_nonneg (K R : ℝ) (q₀ : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (Ψ : (ι → ℝ) → W) (s : ℝ) : 0 ≤ weight K R q₀ M c Ψ s := setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun q => by positivity)

/-- The slopes between two orders. -/
theorem between {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (z x : E) {a n : ℕ} (an : a ≤ n) :
    given G z n x = given G z a x + ∑ j ∈ Finset.Ico a n, ((1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G z) fun _ => x := by
  have := Finset.sum_range_add_sum_Ico (fun j => (1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G z fun _ => x) an
  rw [given, given, ← this]
  rfl

/-- The slopes between the orders `a` and `n + 1` add what the neighbours of the answer say. -/
theorem part_orders [CompleteSpace W] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : (ι → ℝ) → F} (Λ : F →L[ℝ] W →L[ℂ] W) {a n : ℕ} (an : a ≤ n + 1) (smooth : ContDiff ℝ (n + 1 : ℕ) G) {T R : ℝ} (R0 : 0 < R)
    {q₀ p : ℝ → ι → ℝ} (cq : ContinuousOn q₀ (Icc 0 T)) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ s ∈ Icc 0 T, ∀ B, 0 ≤ B → (∀ j, a ≤ j → j ≤ n → ∀ r : Fin j → ι, ‖near K R q₀ p M c A Ψ s r‖ ≤ B) →
      ‖∫ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • Λ (given G (q₀ s) (n + 1) (q - q₀ s) - given G (q₀ s) a (q - q₀ s)) (Ψ q)‖ ≤ C / √K ^ a * B := by
  obtain ⟨D, D0, hD⟩ := slopes_bounded smooth cq
  have Λ0 : 0 ≤ ‖Λ‖ := norm_nonneg Λ
  refine ⟨∑ j ∈ Finset.Ico a (n + 1), (Fintype.card ι : ℝ) ^ j * (‖Λ‖ * D j), Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (mul_nonneg Λ0 (D0 j)), fun K K1 Ψ cΨ s hs B B0 hB => ?_⟩
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  have rK1 : 1 ≤ √K := Real.one_le_sqrt.mpr K1
  obtain ⟨f, hf⟩ : ∃ f : (ι → ℝ) → ℂ, f = fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q) := ⟨_, rfl⟩
  have cf : Continuous f := by rw [hf]; exact packet_cont K R q₀ p M c A s
  have kc : IsCompact (Metric.closedBall (q₀ s) |R|) := isCompact_closedBall _ _
  have zf : ∀ q ∉ Metric.closedBall (q₀ s) |R|, f q = 0 := fun q hq => by rw [hf]; exact packet_out R0 K q₀ p M c A s (ball_far R _ hq)
  have at_f : ∀ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) = f q := fun q => by rw [hf]
  simp only [at_f, between G _ _ an, add_sub_cancel_left, map_sum, ContinuousLinearMap.sum_apply, Finset.smul_sum]
  have i₁ : ∀ j, Integrable fun q => f q • Λ (((1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G (q₀ s)) fun _ => q - q₀ s) (Ψ q) := fun j => by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro kc fun q hq => by rw [zf q hq, zero_smul])
    have : Continuous fun q : ι → ℝ => ((1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G (q₀ s)) fun _ => q - q₀ s := ((1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G (q₀ s)).cont.comp (continuous_pi fun _ => by fun_prop)
    exact cf.smul ((Λ.continuous.comp this).clm_apply cΨ)
  rw [integral_finset_sum _ fun j _ => i₁ j]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨ja, jn⟩ := Finset.mem_Ico.mp hj
  have b : ∀ r : Fin j → ι, ‖∫ q, (((∏ k, (q - q₀ s) (r k) : ℝ) : ℂ) * f q) • Ψ q‖ ≤ B / √K ^ a := fun r => by
    rw [hf]
    beta_reduce
    rw [near_power K0]
    exact div_le_div₀ B0 (hB j ja (by omega) r) (by positivity) (pow_le_pow_right₀ rK1 ja)
  refine (one_order kc cf zf cΨ (q₀ s) ((1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G (q₀ s)) Λ b).trans ?_
  have n1 : ‖(1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G (q₀ s)‖ ≤ D j := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hD j (by omega) s hs)
    rw [div_le_one (by positivity)]
    exact_mod_cast j.factorial_pos
  calc _ ≤ (Fintype.card ι : ℝ) ^ j * (‖Λ‖ * D j) * (B / √K ^ a) := by gcongr
    _ = _ := by ring

/-- What is beyond all these orders is small with the power `n + 1` of `1 / √K`, for the whole state near the place. -/
theorem part_rest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : (ι → ℝ) → F} (Λ : F →L[ℝ] W →L[ℂ] W) {n : ℕ} (smooth : ContDiff ℝ (n + 1 : ℕ) G) {η : ι → ℝ} {V : (ι → ℝ) → ℝ} {T R : ℝ} (R0 : 0 < R)
    {q₀ p : ℝ → ι → ℝ} (cq : ContinuousOn q₀ (Icc 0 T)) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (pk : Packet η V T q₀ p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ s ∈ Icc 0 T,
      ‖∫ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • Λ (G q - given G (q₀ s) (n + 1) (q - q₀ s)) (Ψ q)‖ ≤ C / √K ^ (n + 1) * weight K R q₀ M c Ψ s := by
  obtain ⟨m, m0, held⟩ := pk.held
  obtain ⟨L, L0, hL⟩ := orders_near smooth (tube (R := R) cq)
  have rm := Real.sqrt_pos.mpr m0
  have Λ0 : 0 ≤ ‖Λ‖ := norm_nonneg Λ
  refine ⟨‖Λ‖ * L * ((1 + (n + 1).factorial) * (2 / √m) ^ (n + 1)), by positivity, fun K K1 Ψ cΨ s hs => ?_⟩
  have K0 : 0 < K := by linarith
  refine weigh (weight_cont K q₀ M c cΨ s) (fun q hq => ?_) fun q hq => by rw [packet_out R0 K q₀ p M c A s hq, zero_smul]
  have d : ‖G q - given G (q₀ s) (n + 1) (q - q₀ s)‖ ≤ L * √(far (q - q₀ s)) ^ (n + 1) := by
    have := hL (q₀ s) (q - q₀ s) fun t ht => ⟨(s, t • (q - q₀ s)), ⟨hs, ?_⟩, rfl⟩
    · rw [add_sub_cancel] at this
      exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_far _) _) L0)
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ((norm_le_far _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hq))
  have w := wave_le (n + 1) (R := R) K0 m0 (c := (starRingEnd ℂ) (c s)) (A := A s) (p := p s) (N := fun i j => (starRingEnd ℂ) (M s i j)) (x := q - q₀ s) (by rw [grip_hold]; exact held s hs _)
  rw [Complex.norm_conj, grip_hold, ← mirror] at w
  have l : ‖Λ (G q - given G (q₀ s) (n + 1) (q - q₀ s)) (Ψ q)‖ ≤ ‖Λ‖ * (L * √(far (q - q₀ s)) ^ (n + 1)) * ‖Ψ q‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left d Λ0)) (norm_nonneg _))
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ‖(starRingEnd ℂ) (packet K R q₀ p M c A s q)‖ := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; exact norm_nonneg _
  rw [norm_smul, ← hZ]
  rw [← hZ] at w
  obtain ⟨u, hu⟩ : ∃ u, u = √(far (q - q₀ s)) ^ (n + 1) := ⟨_, rfl⟩
  rw [← hu] at w l
  calc Z * ‖Λ (G q - given G (q₀ s) (n + 1) (q - q₀ s)) (Ψ q)‖ ≤ Z * (‖Λ‖ * (L * u) * ‖Ψ q‖) := mul_le_mul_of_nonneg_left l Z0
    _ = ‖Λ‖ * L * (Z * u) * ‖Ψ q‖ := by ring
    _ ≤ ‖Λ‖ * L * ((1 + (n + 1).factorial) * (2 / √m) ^ (n + 1) / √K ^ (n + 1) * (‖c s‖ * Real.exp (-(K / 4 * hold (M s) (q - q₀ s))))) * ‖Ψ q‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (mul_nonneg Λ0 L0)) (norm_nonneg _)
    _ = _ := by ring

/-- **What a smooth quantity adds near a history.** `G` is anything that depends smoothly on the heavy variables, and `Λ` says how it acts on the content. Its slopes below the order `a` at the history are taken away. What is left adds at most `C / √K ^ a` times the neighbours of the answer, and a part with the power `n + 1` for the rest of the state. -/
theorem part [CompleteSpace W] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : (ι → ℝ) → F} (Λ : F →L[ℝ] W →L[ℂ] W) {a n : ℕ} (an : a ≤ n + 1) (smooth : ContDiff ℝ (n + 1 : ℕ) G) {η : ι → ℝ} {V : (ι → ℝ) → ℝ} {T R : ℝ} (R0 : 0 < R)
    {q₀ p : ℝ → ι → ℝ} (cq : ContinuousOn q₀ (Icc 0 T)) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (pk : Packet η V T q₀ p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ s ∈ Icc 0 T, ∀ B, 0 ≤ B → (∀ j, a ≤ j → j ≤ n → ∀ r : Fin j → ι, ‖near K R q₀ p M c A Ψ s r‖ ≤ B) →
      ‖∫ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • Λ (G q - given G (q₀ s) a (q - q₀ s)) (Ψ q)‖ ≤ C / √K ^ a * B + C / √K ^ (n + 1) * weight K R q₀ M c Ψ s := by
  obtain ⟨C₁, C₁0, h₁⟩ := part_orders Λ an smooth R0 cq (p := p) (M := M) (c := c) (A := A)
  obtain ⟨C₂, C₂0, h₂⟩ := part_rest Λ smooth R0 cq pk
  refine ⟨C₁ + C₂, by positivity, fun K K1 Ψ cΨ s hs B B0 hB => ?_⟩
  have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
  have cf := packet_cont K R q₀ p M c A s
  have kc : IsCompact (Metric.closedBall (q₀ s) |R|) := isCompact_closedBall _ _
  have small : ∀ {X : (ι → ℝ) → F}, Continuous X → Integrable fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q) • Λ (X q) (Ψ q) := fun cX =>
    (cf.smul ((Λ.continuous.comp cX).clm_apply cΨ)).integrable_of_hasCompactSupport (HasCompactSupport.intro kc fun q hq => by rw [packet_out R0 K q₀ p M c A s (ball_far R _ hq), zero_smul])
  have g : ∀ m, Continuous fun q : ι → ℝ => given G (q₀ s) m (q - q₀ s) := fun m => (given_cont G (q₀ s) m).comp (by fun_prop)
  have split : ∀ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • Λ (G q - given G (q₀ s) a (q - q₀ s)) (Ψ q)
      = (starRingEnd ℂ) (packet K R q₀ p M c A s q) • Λ (given G (q₀ s) (n + 1) (q - q₀ s) - given G (q₀ s) a (q - q₀ s)) (Ψ q) + (starRingEnd ℂ) (packet K R q₀ p M c A s q) • Λ (G q - given G (q₀ s) (n + 1) (q - q₀ s)) (Ψ q) := fun q => by
    rw [← smul_add, ← ContinuousLinearMap.add_apply, ← map_add]
    congr 3
    abel
  simp only [split]
  rw [integral_add (small ((g _).sub (g _))) (small (smooth.continuous.sub (g _)))]
  have w0 := weight_nonneg K R q₀ M c Ψ s
  refine (norm_add_le _ _).trans ((add_le_add (h₁ K K1 Ψ cΨ s hs B B0 hB) (h₂ K K1 Ψ cΨ s hs)).trans ?_)
  have e1 : C₁ / √K ^ a ≤ (C₁ + C₂) / √K ^ a := by gcongr; linarith
  have e2 : C₂ / √K ^ (n + 1) ≤ (C₁ + C₂) / √K ^ (n + 1) := by gcongr; linarith
  gcongr

/-- How a number acts on the content. -/
noncomputable def times (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] : ℝ →L[ℝ] W →L[ℂ] W := ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℂ W)

theorem times_apply (r : ℝ) (x : W) : times W r x = (r : ℂ) • x := by
  rw [times, ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, Complex.coe_smul]

/-- What the slopes of the cut add, at one point. -/
noncomputable def rims (K R : ℝ) (η : ι → ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (s : ℝ) (q : ι → ℝ) : ℂ :=
  (starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))) * edge K R η (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))

/-- **What the packet does not follow is the potential beyond its bend**, and what the cut adds. -/
theorem rest_split {K : ℝ} (K0 : K ≠ 0) (R : ℝ) {η : ι → ℝ} {V : (ι → ℝ) → ℝ} {T : ℝ} {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (pk : Packet η V T q₀ p M c A) (Ψ : (ι → ℝ) → W) (s : ℝ) (q : ι → ℝ) :
    rest K η V (fun s q => (starRingEnd ℂ) (packet K R q₀ p M c A s q)) (packet' K R η V q₀ p M c A) (packet₂ K R q₀ p M c A) s q • Ψ q
      = -(Complex.I * K / 2) • (starRingEnd ℂ) (packet K R q₀ p M c A s q) • times W (V q - given V (q₀ s) 3 (q - q₀ s)) (Ψ q) + rims K R η q₀ p M c A s q • Ψ q := by
  have l := three_orders V (q₀ s) (q - q₀ s)
  rw [add_sub_cancel] at l
  have r := rest_is (R := R) K0 (c := (starRingEnd ℂ) (c s)) (A := A s) (V := V q) (V₀ := V (q₀ s)) (η := η) (p := p s) (V₁ := hill V (q₀ s)) (N := fun i j => (starRingEnd ℂ) (M s i j)) (J := bowl V (q₀ s)) (fun i j => congrArg (starRingEnd ℂ) (pk.even s i j)) (q - q₀ s)
  rw [rest]
  simp only [mirror, packet', packet₂]
  rw [r, l, times_apply, smul_smul, smul_smul, ← add_smul]
  congr 1
  rw [wave, rims, edge]
  ring

/-- **The cut adds nothing at any order.** -/
theorem rims_small (n : ℕ) {η : ι → ℝ} {V : (ι → ℝ) → ℝ} {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (pk : Packet η V T q₀ p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ s ∈ Icc 0 T, ‖∫ q, rims K R η q₀ p M c A s q • Ψ q‖ ≤ C / √K ^ n * weight K R q₀ M c Ψ s := by
  obtain ⟨m, m0, held⟩ := pk.held
  obtain ⟨b, b0, hb⟩ : ∃ b, 0 ≤ b ∧ ∀ s ∈ Icc 0 T, ∀ i j, ‖(starRingEnd ℂ) (M s i j)‖ ≤ b := by
    have cM : ContinuousOn (fun s => fun i j => M s i j) (Icc 0 T) := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => fun s hs => (pk.width s hs i j).continuousAt.continuousWithinAt
    obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn cM
    refine ⟨|b|, abs_nonneg b, fun s hs i j => ?_⟩
    rw [Complex.norm_conj]
    exact ((norm_le_pi_norm (M s i) j).trans (norm_le_pi_norm (M s) i)).trans ((hb s hs).trans (le_abs_self b))
  have rm := Real.sqrt_pos.mpr m0
  have e0 : 0 ≤ ∑ i, |η i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have E0 : 0 ≤ edges R b η := by unfold edges; positivity
  refine ⟨edges R b η * (√2 / R) ^ n * ((1 + n.factorial) * (2 / √m) ^ n), by positivity, fun K K1 Ψ cΨ s hs => ?_⟩
  refine weigh (weight_cont K q₀ M c cΨ s) (fun q _ => ?_) fun q hq => ?_
  · have e := edge_small n K1 R0 m0 (c := (starRingEnd ℂ) (c s)) (A := A s) (η := η) (p := p s) b0 (hb s hs) (x := q - q₀ s) (by rw [grip_hold]; exact held s hs _)
    rw [Complex.norm_conj, grip_hold] at e
    rw [norm_smul, rims]
    calc _ ≤ _ := mul_le_mul_of_nonneg_right e (norm_nonneg _)
      _ = _ := by ring
  · obtain ⟨-, z₁, z₂⟩ := cut_far R0 hq.le
    rw [rims, edge, z₁, z₂]
    simp

omit [DecidableEq ι] in
theorem rims_cont (K R : ℝ) (η : ι → ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (s : ℝ) : Continuous (rims K R η q₀ p M c A s) := by
  have := cut₁_cont R
  have := cut₂_cont R
  unfold rims edge phase bend far
  fun_prop

/-- **Every state, every history.** `Ψ` is any solution of the equation without time, with any number of heavy variables. Take any history of the heavy variables that obeys Hamilton's equations, and ask the state what the content is while the heavy variables go along this history (`told`). The answer follows Schrödinger's equation with the energy that the content has on this history. The error is `C / √K` times the neighbours of the answer, the parts of the state that are near the history in place and in motion, and a part that falls with any power of `1 / √K` one wants, for the rest of the state. `C` depends on the history and not on the state or on `K`. -/
theorem every_history [CompleteSpace W] (n : ℕ) {η : ι → ℝ} {V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (smooth : ContDiff ℝ (n + 3 : ℕ) V) (smooth' : ContDiff ℝ (n + 1 : ℕ) h) (self : ∀ q x y, ⟪h q x, y⟫_ℂ = ⟪x, h q y⟫_ℂ) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R)
    {q₀ p : ℝ → ι → ℝ} (y : History η V T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (pk : Packet η V T q₀ p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ (Ψ : (ι → ℝ) → W) (Ψ₁ Ψ₂ : ι → (ι → ℝ) → W), Timeless K η along V h Ψ Ψ₁ Ψ₂ →
      ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ j, 1 ≤ j → j ≤ n + 2 → ∀ r : Fin j → ι, ‖near K R q₀ p M c A Ψ s r‖ ≤ B) → ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ w) →
      ∀ φ : ℝ → W, ContinuousOn φ (Icc 0 T) → (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • h (q₀ s) (φ s))) s) → φ 0 = told K R q₀ p M c A Ψ 0 → ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - φ t‖ ≤ C / √K * B + C / √K ^ (n + 1) * w := by
  have smooth3 : ContDiff ℝ 3 V := smooth.of_le (by exact_mod_cast (by omega : 3 ≤ n + 3))
  obtain ⟨C₁, C₁0, h₁⟩ := part (ContinuousLinearMap.id ℝ (W →L[ℂ] W)) (a := 1) (n := n) (by omega) smooth' R0 y.cont pk
  obtain ⟨C₂, C₂0, h₂⟩ := part (times W) (a := 3) (n := n + 2) (by omega) smooth R0 y.cont pk
  obtain ⟨C₃, C₃0, h₃⟩ := rims_small (W := W) (n + 1) R0 pk
  refine ⟨(C₁ + C₂ + C₃) * T, by positivity, fun K K1 Ψ Ψ₁ Ψ₂ so B B0 hB w hw φ cφ dφ start t ht => ?_⟩
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  have sK : √K ^ 2 = K := Real.sq_sqrt K0.le
  have w0 : 0 ≤ w := (weight_nonneg K R q₀ M c Ψ 0).trans (hw 0 ⟨le_rfl, T0⟩)
  have main := sees K0.ne' smooth.continuous smooth'.continuous self so (good smooth3 R0 K y pk) (q₀ := q₀) (ε := (C₁ + C₂ + C₃) / √K * B + (C₁ + C₂ + C₃) / √K ^ (n + 1) * w) (fun s hs => ?_) cφ dφ start ht
  · refine main.trans ((mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_eq ?_)
    ring
  have i₁ : ‖∫ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • (h q (Ψ q) - h (q₀ s) (Ψ q))‖ ≤ C₁ / √K * B + C₁ / √K ^ (n + 1) * w := by
    have := h₁ K K1 Ψ so.cont s hs B B0 fun j j1 jn => hB s hs j j1 (by omega)
    have g : ∀ q, given h (q₀ s) 1 (q - q₀ s) = h (q₀ s) := fun q => by rw [given, Finset.sum_range_one, iteratedFDeriv_zero_apply]; simp
    simp only [g, ContinuousLinearMap.id_apply, ContinuousLinearMap.sub_apply, pow_one] at this
    refine this.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hw s hs) (by positivity)) _)
  have i₂ : ‖∫ q, rest K η V (fun s q => (starRingEnd ℂ) (packet K R q₀ p M c A s q)) (packet' K R η V q₀ p M c A) (packet₂ K R q₀ p M c A) s q • Ψ q‖ ≤ C₂ / √K * B + C₂ / √K ^ (n + 1) * w + C₃ / √K ^ (n + 1) * w := by
    have kc : IsCompact (Metric.closedBall (q₀ s) |R|) := isCompact_closedBall _ _
    have out : ∀ q ∉ Metric.closedBall (q₀ s) |R|, (starRingEnd ℂ) (packet K R q₀ p M c A s q) = 0 := fun q hq => packet_out R0 K q₀ p M c A s (ball_far R _ hq)
    have a₁ : Integrable fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q) • times W (V q - given V (q₀ s) 3 (q - q₀ s)) (Ψ q) := by
      have g : Continuous fun q : ι → ℝ => given V (q₀ s) 3 (q - q₀ s) := (given_cont V (q₀ s) 3).comp (by fun_prop)
      exact ((packet_cont K R q₀ p M c A s).smul (((times W).continuous.comp (smooth.continuous.sub g)).clm_apply so.cont)).integrable_of_hasCompactSupport (HasCompactSupport.intro kc fun q hq => by rw [out q hq, zero_smul])
    have a₂ : Integrable fun q => rims K R η q₀ p M c A s q • Ψ q :=
      ((rims_cont K R η q₀ p M c A s).smul so.cont).integrable_of_hasCompactSupport (HasCompactSupport.intro kc fun q hq => by
        obtain ⟨-, z₁, z₂⟩ := cut_far R0 (ball_far R _ hq).le
        rw [rims, edge, z₁, z₂]
        simp)
    have a₃ : Integrable fun q => -(Complex.I * K / 2) • (starRingEnd ℂ) (packet K R q₀ p M c A s q) • times W (V q - given V (q₀ s) 3 (q - q₀ s)) (Ψ q) := a₁.smul _
    simp only [rest_split K0.ne' R pk]
    rw [integral_add a₃ a₂, integral_smul]
    have b₁ := h₂ K K1 Ψ so.cont s hs B B0 fun j j1 jn => hB s hs j (by omega) jn
    have b₂ := h₃ K K1 Ψ so.cont s hs
    have half : ‖-(Complex.I * K / 2)‖ = K / 2 := by simp [abs_of_pos K0]
    refine (norm_add_le _ _).trans (add_le_add ?_ (b₂.trans (mul_le_mul_of_nonneg_left (hw s hs) (by positivity))))
    rw [norm_smul, half]
    have c₁ : K / 2 * (C₂ / √K ^ 3 * B) ≤ C₂ / √K * B := by
      have : K / 2 * (C₂ / √K ^ 3 * B) = 1 / 2 * (C₂ / √K * B) := by
        nth_rewrite 1 [← sK]
        field_simp
      rw [this]
      have : 0 ≤ C₂ / √K * B := by positivity
      linarith
    have c₂ : K / 2 * (C₂ / √K ^ (n + 2 + 1) * w) ≤ C₂ / √K ^ (n + 1) * w := by
      have : K / 2 * (C₂ / √K ^ (n + 2 + 1) * w) = 1 / 2 * (C₂ / √K ^ (n + 1) * w) := by
        nth_rewrite 1 [← sK]
        rw [show n + 2 + 1 = (n + 1) + 2 by ring, pow_add (√K) (n + 1) 2]
        field_simp
      rw [this]
      have : 0 ≤ C₂ / √K ^ (n + 1) * w := by positivity
      linarith
    calc _ ≤ K / 2 * (C₂ / √K ^ 3 * B + C₂ / √K ^ (n + 2 + 1) * w) := mul_le_mul_of_nonneg_left (b₁.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hw s hs) (by positivity)) _)) (by positivity)
      _ = K / 2 * (C₂ / √K ^ 3 * B) + K / 2 * (C₂ / √K ^ (n + 2 + 1) * w) := by ring
      _ ≤ _ := add_le_add c₁ c₂
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
  refine (add_le_add i₁ i₂).trans ?_
  have : 0 ≤ C₃ / √K * B := by positivity
  have e : (C₁ + C₂ + C₃) / √K * B + (C₁ + C₂ + C₃) / √K ^ (n + 1) * w = C₁ / √K * B + C₁ / √K ^ (n + 1) * w + (C₂ / √K * B + C₂ / √K ^ (n + 1) * w + C₃ / √K ^ (n + 1) * w) + C₃ / √K * B := by ring
  rw [e]
  linarith

omit [DecidableEq ι] in
/-- The neighbours are never larger than the weight of the whole state near the place. -/
theorem near_le [DecidableEq ι] (j : ℕ) {η : ι → ℝ} {V : (ι → ℝ) → ℝ} {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (pk : Packet η V T q₀ p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ s ∈ Icc 0 T, ∀ r : Fin j → ι, ‖near K R q₀ p M c A Ψ s r‖ ≤ C * weight K R q₀ M c Ψ s := by
  obtain ⟨m, m0, held⟩ := pk.held
  have rm := Real.sqrt_pos.mpr m0
  refine ⟨(1 + j.factorial) * (2 / √m) ^ j, by positivity, fun K K1 Ψ cΨ s hs r => ?_⟩
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  refine weigh (weight_cont K q₀ M c cΨ s) (fun q _ => ?_) fun q hq => by rw [packet_out R0 K q₀ p M c A s hq, mul_zero, zero_smul]
  have w := wave_le j (R := R) K0 m0 (c := (starRingEnd ℂ) (c s)) (A := A s) (p := p s) (N := fun i j => (starRingEnd ℂ) (M s i j)) (x := q - q₀ s) (by rw [grip_hold]; exact held s hs _)
  rw [Complex.norm_conj, grip_hold, ← mirror] at w
  have d : ‖((∏ k, √K * (q - q₀ s) (r k) : ℝ) : ℂ)‖ ≤ √K ^ j * √(far (q - q₀ s)) ^ j := by
    rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod, ← mul_pow]
    refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => ?_).trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    rw [abs_mul, abs_of_pos rK]
    exact mul_le_mul_of_nonneg_left (one_le _ _) rK.le
  rw [norm_smul, norm_mul]
  calc _ ≤ √K ^ j * √(far (q - q₀ s)) ^ j * ‖(starRingEnd ℂ) (packet K R q₀ p M c A s q)‖ * ‖Ψ q‖ := by gcongr
    _ = √K ^ j * (‖(starRingEnd ℂ) (packet K R q₀ p M c A s q)‖ * √(far (q - q₀ s)) ^ j) * ‖Ψ q‖ := by ring
    _ ≤ √K ^ j * ((1 + j.factorial) * (2 / √m) ^ j / √K ^ j * (‖c s‖ * Real.exp (-(K / 4 * hold (M s) (q - q₀ s))))) * ‖Ψ q‖ := by gcongr
    _ = _ := by field_simp

/-- **The short form.** Every answer follows Schrödinger's equation up to `C / √K` times the weight of the state near the history. This asks less of the potential, but the weight also counts parts of the state that are at the right place and move in another way. With three or more heavy variables these can be so many that only the long form says something. -/
theorem every_history_short [CompleteSpace W] {η : ι → ℝ} {V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (smooth : ContDiff ℝ 3 V) (smooth' : ContDiff ℝ 1 h) (self : ∀ q x y, ⟪h q x, y⟫_ℂ = ⟪x, h q y⟫_ℂ) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R)
    {q₀ p : ℝ → ι → ℝ} (y : History η V T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (pk : Packet η V T q₀ p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ (Ψ : (ι → ℝ) → W) (Ψ₁ Ψ₂ : ι → (ι → ℝ) → W), Timeless K η along V h Ψ Ψ₁ Ψ₂ → ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ w) →
      ∀ φ : ℝ → W, ContinuousOn φ (Icc 0 T) → (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • h (q₀ s) (φ s))) s) → φ 0 = told K R q₀ p M c A Ψ 0 → ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - φ t‖ ≤ C / √K * w := by
  obtain ⟨C, C0, hC⟩ := every_history 0 (by exact_mod_cast smooth) (by exact_mod_cast smooth') self T0 R0 y pk
  obtain ⟨D₁, D₁0, h₁⟩ := near_le (W := W) 1 R0 pk
  obtain ⟨D₂, D₂0, h₂⟩ := near_le (W := W) 2 R0 pk
  refine ⟨C * (D₁ + D₂ + 1), by positivity, fun K K1 Ψ Ψ₁ Ψ₂ so w hw φ cφ dφ start t ht => ?_⟩
  have w0 : 0 ≤ w := (weight_nonneg K R q₀ M c Ψ 0).trans (hw 0 ⟨le_rfl, T0⟩)
  refine (hC K K1 Ψ Ψ₁ Ψ₂ so ((D₁ + D₂) * w) (by positivity) (fun s hs j j1 j2 r => ?_) w hw φ cφ dφ start t ht).trans_eq (by rw [zero_add, pow_one]; ring)
  have j' : j = 1 ∨ j = 2 := by omega
  rcases j' with rfl | rfl
  · refine (h₁ K K1 Ψ so.cont s hs r).trans ((mul_le_mul_of_nonneg_left (hw s hs) D₁0).trans ?_)
    nlinarith [mul_nonneg D₂0 w0]
  · refine (h₂ K K1 Ψ so.cont s hs r).trans ((mul_le_mul_of_nonneg_left (hw s hs) D₂0).trans ?_)
    nlinarith [mul_nonneg D₁0 w0]

#print axioms near_told
#print axioms near_power
#print axioms given_cont
#print axioms slopes_bounded
#print axioms packet_cont
#print axioms packet_out
#print axioms ball_far
#print axioms weight_cont
#print axioms weight_nonneg
#print axioms between
#print axioms part_orders
#print axioms part_rest
#print axioms part
#print axioms times_apply
#print axioms rest_split
#print axioms rims_small
#print axioms rims_cont
#print axioms every_history
#print axioms near_le
#print axioms every_history_short
end Everyhistory
