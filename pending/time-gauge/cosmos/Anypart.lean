import Anywave

/- **What a smooth quantity adds near a history, for a quantity that changes along the history.**

The estimates of `Everyhistory` for the packet times any number of distances from its middle (`front`), each measured in widths of the packet. Seen through such a wave the state gives a neighbour of the answer (`beside`).

**What is proved.** Take a smooth quantity `G` that depends on the distance and on what the history is doing at the moment. Take its slopes below the order `a` at the history away. What is left adds at most `C / √K ^ a` times the neighbours of the answer, and a part with any power of `1 / √K` for the rest of the state (`beside_part`). What is zero near the middle adds only the second part (`beside_rim`). -/
namespace Anypart
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- A product of distances, each measured in widths `1 / √K` of the packet. -/
noncomputable def front (K : ℝ) (l : List ι) (x : ι → ℝ) : ℝ := (l.map fun i => √K * x i).prod

omit [Fintype ι] in
theorem front_cont (K : ℝ) : ∀ l : List ι, Continuous (front K l)
  | [] => by unfold front; simpa using continuous_const
  | i :: l => by
    have := front_cont K l
    have e : front K (i :: l) = fun x => √K * x i * front K l x := by funext x; simp [front]
    rw [e]
    fun_prop

omit [Fintype ι] in
theorem front_nil (K : ℝ) (x : ι → ℝ) : front K [] x = 1 := by simp [front]

omit [Fintype ι] in
theorem front_cons (K : ℝ) (i : ι) (l : List ι) (x : ι → ℝ) : front K (i :: l) x = √K * x i * front K l x := by simp [front]

omit [Fintype ι] in
theorem front_word (K : ℝ) (l : List ι) {j : ℕ} (r : Fin j → ι) (x : ι → ℝ) : front K (List.ofFn r ++ l) x = (√K ^ j * ∏ k, x (r k)) * front K l x := by
  rw [front, List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn, front]
  congr 1
  simp only [comp_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem front_le {K : ℝ} (K0 : 0 ≤ K) (x : ι → ℝ) : ∀ l : List ι, |front K l x| ≤ √K ^ l.length * √(far x) ^ l.length
  | [] => by simp [front]
  | i :: l => by
    rw [front_cons, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg K), List.length_cons, pow_succ', pow_succ']
    calc _ ≤ √K * √(far x) * (√K ^ l.length * √(far x) ^ l.length) := mul_le_mul (mul_le_mul_of_nonneg_left (one_le x i) (Real.sqrt_nonneg K)) (front_le K0 x l) (abs_nonneg _) (by positivity)
      _ = _ := by ring

/-- **A neighbour of the answer**: the state seen through the packet times some distances from the history, each measured in widths of the packet. -/
noncomputable def beside (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (Ψ : (ι → ℝ) → W) (s : ℝ) (l : List ι) : W :=
  ∫ q, ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q

theorem beside_nil (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (Ψ : (ι → ℝ) → W) (s : ℝ) : beside K R q₀ p M c A Ψ s [] = told K R q₀ p M c A Ψ s := by
  simp [beside, told, front]

/-- These are the neighbours of `Everyhistory`. -/
theorem beside_near (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (Ψ : (ι → ℝ) → W) (s : ℝ) {j : ℕ} (r : Fin j → ι) : beside K R q₀ p M c A Ψ s (List.ofFn r) = near K R q₀ p M c A Ψ s r := by
  simp only [beside, near, front, List.map_ofFn, List.prod_ofFn, comp_apply]

/-- The packet times some distances and a further word of distances. -/
theorem beside_word {K : ℝ} (K0 : 0 < K) (R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (Ψ : (ι → ℝ) → W) (s : ℝ) (l : List ι) {j : ℕ} (r : Fin j → ι) :
    ‖∫ q, (((∏ k, (q - q₀ s) (r k) : ℝ) : ℂ) * ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q))) • Ψ q‖ = ‖beside K R q₀ p M c A Ψ s (List.ofFn r ++ l)‖ / √K ^ j := by
  have rK := Real.sqrt_pos.mpr K0
  have e : beside K R q₀ p M c A Ψ s (List.ofFn r ++ l) = ((√K ^ j : ℝ) : ℂ) • ∫ q, (((∏ k, (q - q₀ s) (r k) : ℝ) : ℂ) * ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q))) • Ψ q := by
    rw [beside, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    beta_reduce
    rw [front_word, smul_smul, Complex.ofReal_mul, Complex.ofReal_mul]
    congr 1
    ring
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp

section
variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- A slope of the order `j` of a quantity that depends on the distance through a linear map. -/
theorem slope_norm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ} (D : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F) (ℓ : (ι → ℝ) →L[ℝ] E) :
    ‖D.compContinuousLinearMap fun _ => ℓ‖ ≤ ‖D‖ * ‖ℓ‖ ^ j := by
  refine (D.norm_compContinuousLinearMap_le _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The slopes up to some order along a path in any space are bounded. -/
theorem slopes_along {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {n : ℕ} (smooth : ContDiff ℝ (n + 1 : ℕ) G) {T : ℝ} {e : ℝ → E} (ce : ContinuousOn e (Icc 0 T)) :
    ∃ D : ℕ → ℝ, (∀ j, 0 ≤ D j) ∧ ∀ j ≤ n, ∀ s ∈ Icc 0 T, ‖iteratedFDeriv ℝ j G (e s)‖ ≤ D j := by
  have one : ∀ j : ℕ, ∃ D, 0 ≤ D ∧ (j ≤ n → ∀ s ∈ Icc 0 T, ‖iteratedFDeriv ℝ j G (e s)‖ ≤ D) := fun j => by
    by_cases h : j ≤ n
    · have c : Continuous (iteratedFDeriv ℝ j G) := smooth.continuous_iteratedFDeriv (by exact_mod_cast (by omega : j ≤ n + 1))
      obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (c.comp_continuousOn ce)
      exact ⟨|D|, abs_nonneg D, fun _ s hs => (hD s hs).trans (le_abs_self D)⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  choose D D0 hD using one
  exact ⟨D, D0, hD⟩

/-- The slopes between the orders `a` and `n + 1` add what the neighbours say. -/
theorem beside_orders [CompleteSpace W] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (Λ : F →L[ℝ] W →L[ℂ] W) (m : ℕ) {a n : ℕ} (an : a ≤ n + 1) (smooth : ContDiff ℝ (n + 1 : ℕ) G) {T R : ℝ} (R0 : 0 < R)
    {e : ℝ → E} (ce : ContinuousOn e (Icc 0 T)) (ℓ : (ι → ℝ) →L[ℝ] E) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, a + m ≤ l'.length → l'.length ≤ n + m → ‖beside K R q₀ p M c A Ψ s l'‖ ≤ B) →
      ‖∫ q, ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Λ (given G (e s) (n + 1) (ℓ (q - q₀ s)) - given G (e s) a (ℓ (q - q₀ s))) (Ψ q)‖ ≤ C / √K ^ a * B := by
  obtain ⟨D, D0, hD⟩ := slopes_along smooth ce
  have Λ0 : 0 ≤ ‖Λ‖ := norm_nonneg Λ
  have ℓ0 : 0 ≤ ‖ℓ‖ := norm_nonneg ℓ
  refine ⟨∑ j ∈ Finset.Ico a (n + 1), (Fintype.card ι : ℝ) ^ j * (‖Λ‖ * (D j * ‖ℓ‖ ^ j)), Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (mul_nonneg Λ0 (mul_nonneg (D0 j) (by positivity))), fun K K1 Ψ cΨ s hs l hl B B0 hB => ?_⟩
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  have rK1 : 1 ≤ √K := Real.one_le_sqrt.mpr K1
  obtain ⟨f, hf⟩ : ∃ f : (ι → ℝ) → ℂ, f = fun q => (front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q) := ⟨_, rfl⟩
  have cf : Continuous f := by
    rw [hf]
    exact (Complex.continuous_ofReal.comp ((front_cont K l).comp (by fun_prop))).mul (packet_cont K R q₀ p M c A s)
  have kc : IsCompact (Metric.closedBall (q₀ s) |R|) := isCompact_closedBall _ _
  have zf : ∀ q ∉ Metric.closedBall (q₀ s) |R|, f q = 0 := fun q hq => by rw [hf]; beta_reduce; rw [packet_out R0 K q₀ p M c A s (ball_far R _ hq), mul_zero]
  have at_f : ∀ q, (front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q) = f q := fun q => by rw [hf]
  have turned : ∀ (j : ℕ) (x : ι → ℝ), (((1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G (e s)) fun _ => ℓ x) = ((1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G (e s)).compContinuousLinearMap (fun _ => ℓ) fun _ => x := fun j x => rfl
  simp only [at_f, between G _ _ an, add_sub_cancel_left, map_sum, ContinuousLinearMap.sum_apply, Finset.smul_sum, turned]
  have i₁ : ∀ j, Integrable fun q => f q • Λ (((1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G (e s)).compContinuousLinearMap (fun _ => ℓ) fun _ => q - q₀ s) (Ψ q) := fun j => by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro kc fun q hq => by rw [zf q hq, zero_smul])
    have : Continuous fun q : ι → ℝ => ((1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G (e s)).compContinuousLinearMap (fun _ => ℓ) fun _ => q - q₀ s := (ContinuousMultilinearMap.cont _).comp (continuous_pi fun _ => by fun_prop)
    exact cf.smul ((Λ.continuous.comp this).clm_apply cΨ)
  rw [integral_finset_sum _ fun j _ => i₁ j]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨ja, jn⟩ := Finset.mem_Ico.mp hj
  have b : ∀ r : Fin j → ι, ‖∫ q, (((∏ k, (q - q₀ s) (r k) : ℝ) : ℂ) * f q) • Ψ q‖ ≤ B / √K ^ a := fun r => by
    rw [hf]
    beta_reduce
    rw [beside_word K0]
    have len : (List.ofFn r ++ l).length = j + m := by rw [List.length_append, List.length_ofFn, hl]
    exact div_le_div₀ B0 (hB _ (by omega) (by omega)) (by positivity) (pow_le_pow_right₀ rK1 ja)
  refine (one_order kc cf zf cΨ (q₀ s) _ Λ b).trans ?_
  have n1 : ‖((1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G (e s)).compContinuousLinearMap fun _ => ℓ‖ ≤ D j * ‖ℓ‖ ^ j := by
    refine (slope_norm _ ℓ).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hD j (by omega) s hs)
    rw [div_le_one (by positivity)]
    exact_mod_cast j.factorial_pos
  calc _ ≤ (Fintype.card ι : ℝ) ^ j * (‖Λ‖ * (D j * ‖ℓ‖ ^ j)) * (B / √K ^ a) := by gcongr
    _ = _ := by ring

/-- How sharp a packet is, along a whole history. -/
def Held (T : ℝ) (M : ℝ → ι → ι → ℂ) : Prop := ∃ m, 0 < m ∧ ∀ s ∈ Icc 0 T, ∀ x : ι → ℝ, m * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * (M s i j).im * x j

omit [DecidableEq ι] in
/-- The packet times some distances and a power of the distance. -/
theorem front_wave {K : ℝ} (K1 : 1 ≤ K) (R : ℝ) {m : ℝ} (m0 : 0 < m) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} {s : ℝ} (held : ∀ x : ι → ℝ, m * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * (M s i j).im * x j) (l : List ι) (n : ℕ) (q : ι → ℝ) :
    ‖(front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)‖ * √(far (q - q₀ s)) ^ n ≤ (1 + (n + l.length).factorial) * (2 / √m) ^ (n + l.length) / √K ^ n * (‖c s‖ * Real.exp (-(K / 4 * hold (M s) (q - q₀ s)))) := by
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  have w := wave_le (n + l.length) (R := R) K0 m0 (c := (starRingEnd ℂ) (c s)) (A := A s) (p := p s) (N := fun i j => (starRingEnd ℂ) (M s i j)) (x := q - q₀ s) (by rw [grip_hold]; exact held _)
  rw [Complex.norm_conj, grip_hold, ← mirror] at w
  have d := front_le K0.le (q - q₀ s) l
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ √K ^ l.length * √(far (q - q₀ s)) ^ l.length * ‖(starRingEnd ℂ) (packet K R q₀ p M c A s q)‖ * √(far (q - q₀ s)) ^ n := by gcongr
    _ = √K ^ l.length * (‖(starRingEnd ℂ) (packet K R q₀ p M c A s q)‖ * √(far (q - q₀ s)) ^ (n + l.length)) := by rw [pow_add]; ring
    _ ≤ √K ^ l.length * ((1 + (n + l.length).factorial) * (2 / √m) ^ (n + l.length) / √K ^ (n + l.length) * (‖c s‖ * Real.exp (-(K / 4 * hold (M s) (q - q₀ s))))) := mul_le_mul_of_nonneg_left w (by positivity)
    _ = _ := by rw [pow_add (√K) n]; field_simp

omit [DecidableEq ι] in
/-- What is beyond all these orders is small with the power `n + 1` of `1 / √K`, for the whole state near the place. -/
theorem beside_rest {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (Λ : F →L[ℝ] W →L[ℂ] W) (m : ℕ) {n : ℕ} (smooth : ContDiff ℝ (n + 1 : ℕ) G) {T R : ℝ} (R0 : 0 < R)
    {e : ℝ → E} (ce : ContinuousOn e (Icc 0 T)) (ℓ : (ι → ℝ) →L[ℝ] E) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (held : Held T M) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m →
      ‖∫ q, ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Λ (G (e s + ℓ (q - q₀ s)) - given G (e s) (n + 1) (ℓ (q - q₀ s))) (Ψ q)‖ ≤ C / √K ^ (n + 1) * weight K R q₀ M c Ψ s := by
  obtain ⟨μ, μ0, held⟩ := held
  have tube' : IsCompact ((fun z : ℝ × (ι → ℝ) => e z.1 + ℓ z.2) '' (Icc 0 T ×ˢ Metric.closedBall (0 : ι → ℝ) |R|)) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn ((ce.comp continuousOn_fst fun _ hp => hp.1).add (ℓ.continuous.comp continuous_snd).continuousOn)
  obtain ⟨L, L0, hL⟩ := orders_near smooth tube'
  have rm := Real.sqrt_pos.mpr μ0
  have Λ0 : 0 ≤ ‖Λ‖ := norm_nonneg Λ
  have ℓ0 : 0 ≤ ‖ℓ‖ := norm_nonneg ℓ
  refine ⟨‖Λ‖ * (L * ‖ℓ‖ ^ (n + 1)) * ((1 + (n + 1 + m).factorial) * (2 / √μ) ^ (n + 1 + m)), by positivity, fun K K1 Ψ cΨ s hs l hl => ?_⟩
  have K0 : 0 < K := by linarith
  refine weigh (weight_cont K q₀ M c cΨ s) (fun q hq => ?_) fun q hq => by rw [packet_out R0 K q₀ p M c A s hq, mul_zero, zero_smul]
  have d : ‖G (e s + ℓ (q - q₀ s)) - given G (e s) (n + 1) (ℓ (q - q₀ s))‖ ≤ L * ‖ℓ‖ ^ (n + 1) * √(far (q - q₀ s)) ^ (n + 1) := by
    have := hL (e s) (ℓ (q - q₀ s)) fun t ht => ⟨(s, t • (q - q₀ s)), ⟨hs, ?_⟩, by simp⟩
    · refine this.trans ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_far _) ℓ0)) _) L0
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ((norm_le_far _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hq))
  have w := front_wave K1 R μ0 (q₀ := q₀) (p := p) (c := c) (A := A) (held s hs) l (n + 1) q
  rw [hl] at w
  have l' : ‖Λ (G (e s + ℓ (q - q₀ s)) - given G (e s) (n + 1) (ℓ (q - q₀ s))) (Ψ q)‖ ≤ ‖Λ‖ * (L * ‖ℓ‖ ^ (n + 1) * √(far (q - q₀ s)) ^ (n + 1)) * ‖Ψ q‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left d Λ0)) (norm_nonneg _))
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ‖(front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)‖ := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; exact norm_nonneg _
  rw [norm_smul, ← hZ]
  rw [← hZ] at w
  obtain ⟨u, hu⟩ : ∃ u, u = √(far (q - q₀ s)) ^ (n + 1) := ⟨_, rfl⟩
  rw [← hu] at w l'
  obtain ⟨L', hL'⟩ : ∃ L', L' = L * ‖ℓ‖ ^ (n + 1) := ⟨_, rfl⟩
  have L0' : 0 ≤ L' := by rw [hL']; positivity
  rw [← hL'] at l' ⊢
  calc Z * ‖Λ (G (e s + ℓ (q - q₀ s)) - given G (e s) (n + 1) (ℓ (q - q₀ s))) (Ψ q)‖ ≤ Z * (‖Λ‖ * (L' * u) * ‖Ψ q‖) := mul_le_mul_of_nonneg_left l' Z0
    _ = ‖Λ‖ * L' * (Z * u) * ‖Ψ q‖ := by ring
    _ ≤ ‖Λ‖ * L' * ((1 + (n + 1 + m).factorial) * (2 / √μ) ^ (n + 1 + m) / √K ^ (n + 1) * (‖c s‖ * Real.exp (-(K / 4 * hold (M s) (q - q₀ s))))) * ‖Ψ q‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (mul_nonneg Λ0 L0')) (norm_nonneg _)
    _ = _ := by ring

omit [DecidableEq ι] in
/-- Something continuous against the packet and the state can be added up. -/
theorem beside_adds {R : ℝ} (R0 : 0 < R) (K : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (s : ℝ) (l : List ι) {X : (ι → ℝ) → W} (cX : Continuous X) :
    Integrable fun q => ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • X q :=
  (((Complex.continuous_ofReal.comp ((front_cont K l).comp (by fun_prop))).mul (packet_cont K R q₀ p M c A s)).smul cX).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (q₀ s) |R|) fun q hq => by simp only [comp_apply]; rw [packet_out R0 K q₀ p M c A s (ball_far R _ hq), mul_zero, zero_smul])

/-- **What a smooth quantity adds near a history.** -/
theorem beside_part [CompleteSpace W] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (Λ : F →L[ℝ] W →L[ℂ] W) (m : ℕ) {a n : ℕ} (an : a ≤ n + 1) (smooth : ContDiff ℝ (n + 1 : ℕ) G) {T R : ℝ} (R0 : 0 < R)
    {e : ℝ → E} (ce : ContinuousOn e (Icc 0 T)) (ℓ : (ι → ℝ) →L[ℝ] E) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (held : Held T M) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, a + m ≤ l'.length → l'.length ≤ n + m → ‖beside K R q₀ p M c A Ψ s l'‖ ≤ B) →
      ‖∫ q, ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Λ (G (e s + ℓ (q - q₀ s)) - given G (e s) a (ℓ (q - q₀ s))) (Ψ q)‖ ≤ C / √K ^ a * B + C / √K ^ (n + 1) * weight K R q₀ M c Ψ s := by
  obtain ⟨C₁, C₁0, h₁⟩ := beside_orders Λ m an smooth R0 ce ℓ (q₀ := q₀) (p := p) (M := M) (c := c) (A := A)
  obtain ⟨C₂, C₂0, h₂⟩ := beside_rest Λ m smooth R0 ce ℓ (q₀ := q₀) (p := p) (M := M) (c := c) (A := A) held
  refine ⟨C₁ + C₂, by positivity, fun K K1 Ψ cΨ s hs l hl B B0 hB => ?_⟩
  have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
  have small : ∀ {X : (ι → ℝ) → F}, Continuous X → Integrable fun q => ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Λ (X q) (Ψ q) := fun cX => beside_adds R0 K q₀ p M c A s l ((Λ.continuous.comp cX).clm_apply cΨ)
  have g : ∀ m, Continuous fun q : ι → ℝ => given G (e s) m (ℓ (q - q₀ s)) := fun m => (given_cont G (e s) m).comp (by fun_prop)
  have g' : Continuous fun q : ι → ℝ => G (e s + ℓ (q - q₀ s)) := smooth.continuous.comp (by fun_prop)
  have split : ∀ q, ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Λ (G (e s + ℓ (q - q₀ s)) - given G (e s) a (ℓ (q - q₀ s))) (Ψ q)
      = ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Λ (given G (e s) (n + 1) (ℓ (q - q₀ s)) - given G (e s) a (ℓ (q - q₀ s))) (Ψ q)
        + ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Λ (G (e s + ℓ (q - q₀ s)) - given G (e s) (n + 1) (ℓ (q - q₀ s))) (Ψ q) := fun q => by
    rw [← smul_add, ← ContinuousLinearMap.add_apply, ← map_add]
    congr 3
    abel
  simp only [split]
  rw [integral_add (small ((g _).sub (g _))) (small (g'.sub (g _)))]
  have w0 := weight_nonneg K R q₀ M c Ψ s
  refine (norm_add_le _ _).trans ((add_le_add (h₁ K K1 Ψ cΨ s hs l hl B B0 hB) (h₂ K K1 Ψ cΨ s hs l hl)).trans ?_)
  have e1 : C₁ / √K ^ a ≤ (C₁ + C₂) / √K ^ a := by gcongr; linarith
  have e2 : C₂ / √K ^ (n + 1) ≤ (C₁ + C₂) / √K ^ (n + 1) := by gcongr; linarith
  gcongr

omit [DecidableEq ι] in
/-- **What is zero near the middle adds nothing at any order.** `ρ` may also depend on `κ = K⁻¹` and on the moment. -/
theorem beside_rim (m n : ℕ) {T R : ℝ} (R0 : 0 < R) {ρ : ℝ × ℝ × (ι → ℝ) → ℂ} (cρ : ContinuousOn ρ (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ)) (near : ∀ κ s x, far x ≤ R ^ 2 / 2 → ρ (κ, s, x) = 0) (out : ∀ κ s x, R ^ 2 ≤ far x → ρ (κ, s, x) = 0)
    {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (held : Held T M) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m →
      ‖∫ q, ((front K l (q - q₀ s) : ℂ) * ((starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))) * ρ (K⁻¹, s, q - q₀ s)))) • Ψ q‖ ≤ C / √K ^ n * weight K R q₀ M c Ψ s := by
  obtain ⟨μ, μ0, held⟩ := held
  have rm := Real.sqrt_pos.mpr μ0
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall (0 : ι → ℝ) |R|))).exists_bound_of_continuousOn (cρ.mono (prod_mono_right (prod_mono_right (subset_univ _))))
  refine ⟨R ^ m * (|D| * (√2 / R) ^ (n + m) * ((1 + (n + m).factorial) * (2 / √μ) ^ (n + m))), by positivity, fun K K1 Ψ cΨ s hs l hl => ?_⟩
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  refine weigh (weight_cont K q₀ M c cΨ s) (fun q hq => ?_) fun q hq => by rw [out _ _ _ hq.le]; simp
  have e := off_small (n + m) K0 R0 μ0 (c := (starRingEnd ℂ) (c s)) (A := A s) (p := p s) (N := fun i j => (starRingEnd ℂ) (M s i j)) (x := q - q₀ s) (e := ρ (K⁻¹, s, q - q₀ s)) (D := |D|)
    (by rw [grip_hold]; exact held s hs _) (abs_nonneg D) (near _ _ _) (out _ _ _) fun h => (hD _ ⟨⟨by positivity, inv_le_one_of_one_le₀ K1⟩, hs, by
      rw [mem_closedBall_zero_iff]
      exact (norm_le_far _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h)⟩).trans (le_abs_self D)
  rw [Complex.norm_conj, grip_hold] at e
  have uR : √(far (q - q₀ s)) ≤ R := by rw [← Real.sqrt_sq R0.le]; exact Real.sqrt_le_sqrt hq
  have f : ‖(front K l (q - q₀ s) : ℂ)‖ ≤ √K ^ m * R ^ m := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (front_le K0.le _ l).trans ?_
    rw [hl]
    gcongr
  rw [norm_smul, norm_mul]
  calc _ ≤ √K ^ m * R ^ m * (|D| * (√2 / R) ^ (n + m) * ((1 + (n + m).factorial) * (2 / √μ) ^ (n + m) / √K ^ (n + m)) * (‖c s‖ * Real.exp (-(K / 4 * hold (M s) (q - q₀ s))))) * ‖Ψ q‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul f e (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = _ := by rw [pow_add (√K) n]; field_simp

omit [DecidableEq ι] in
/-- The neighbours are never larger than the weight of the whole state near the place. -/
theorem beside_le (m : ℕ) {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (held : Held T M) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ‖beside K R q₀ p M c A Ψ s l‖ ≤ C * weight K R q₀ M c Ψ s := by
  obtain ⟨μ, μ0, held⟩ := held
  have rm := Real.sqrt_pos.mpr μ0
  refine ⟨(1 + (0 + m).factorial) * (2 / √μ) ^ (0 + m), by positivity, fun K K1 Ψ cΨ s hs l hl => ?_⟩
  refine weigh (weight_cont K q₀ M c cΨ s) (fun q _ => ?_) fun q hq => by rw [packet_out R0 K q₀ p M c A s hq, mul_zero, zero_smul]
  have w := front_wave K1 R μ0 (q₀ := q₀) (p := p) (c := c) (A := A) (held s hs) l 0 q
  rw [pow_zero, pow_zero, mul_one, div_one, hl] at w
  rw [norm_smul]
  calc _ ≤ _ := mul_le_mul_of_nonneg_right w (norm_nonneg _)
    _ = _ := by ring
end

#print axioms front_cont
#print axioms front_nil
#print axioms front_cons
#print axioms front_word
#print axioms front_le
#print axioms beside_nil
#print axioms beside_near
#print axioms beside_word
#print axioms slope_norm
#print axioms slopes_along
#print axioms beside_orders
#print axioms front_wave
#print axioms beside_rest
#print axioms beside_adds
#print axioms beside_part
#print axioms beside_rim
#print axioms beside_le
end Anypart
