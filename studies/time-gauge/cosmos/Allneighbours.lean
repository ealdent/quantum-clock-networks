import Manystarts
import Anytrue

/- **The change of the neighbours, for many starts at once.**

A state is looked at with a packet that goes along a history of the heavy variables. The packet times some distances from the history (`Anypart.front`) gives the neighbours of the answer (`Anypart.beside`; with no distance it is the answer itself, `told`). `Anypart` and `Anytime` bound them along one history. To go through the neighbours one after the other, and to add up over all starts in a bounded region, one needs how each neighbour changes along its history, with numbers that do not depend on the start. This file gives that for a family of histories with their packets (`Manystarts.Flows`).

**What is proved.**

* `beside_orders`, `beside_rest`, `beside_part`, `beside_rim`, `beside_le`: the estimates of `Anypart`, with one number for all starts `z` in `Z` and all moments in `[0, T]`. `beside_two` is `beside_part` with the first order that is left apart from the higher ones.
* `neighbours_le`: every neighbour with at most `m` distances is at most `C` times the weight of the state near the place.
* `change`: the slope of a neighbour along one history, exactly. It is the energy that the content has on the history, the part in which the energy is not the one on the history, and the parts listed in `rests`.
* `neighbours_move`: each neighbour with at most `m` distances follows Schrödinger's equation with the energy that the content has on the history, up to a remainder. The remainder is at most `C` times the neighbours with at most `m` distances, plus `C / √K` times the neighbours with at most `m + n + 2` distances, plus `C / √K ^ (n + 1)` times the weight. For the answer itself the first of the three is absent. `neighbours_cont`: each neighbour is continuous in the moment on `[0, T]`.
* `rule_near`: Hamilton's function on the history times the answer is at most `C / √K` times the neighbours with at most `n + 2` distances, plus `C / √K ^ (n + 1)` times the weight.

In all of these `C` is the same for all starts in `Z`, all moments and all `K ≥ 1`.

**What this does not show.** The first part of the remainder in `neighbours_move` does not fall with `K`. It comes from the neighbours with as many distances as the one that changes (the first slope of the speed of the history, and the width of the packet) and from those with two distances less (the metric). So this theorem alone does not say that a neighbour stays small: for that one has to go through the lengths one after the other, which is not done here. The sum over the starts is not done here either. No value is given for the numbers `C`; they depend on `m`, `n`, `R`, `T`, the equation and the family. The state has to obey the equation near the history of every start that is used. The slope in `neighbours_move` is taken at the moments strictly between `0` and `T`. -/
namespace Allneighbours

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Anytime Manystarts

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {P : Type*} [TopologicalSpace P]

/-- The slopes up to some order are bounded on a closed and bounded set of parameters. -/
theorem slopes_on {Y : Type*} [TopologicalSpace Y] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {n : ℕ} (smooth : ContDiff ℝ (n + 1 : ℕ) G) {S : Set Y} (hS : IsCompact S) {e : Y → E} (ce : ContinuousOn e S) :
    ∃ D : ℕ → ℝ, (∀ j, 0 ≤ D j) ∧ ∀ j ≤ n, ∀ y ∈ S, ‖iteratedFDeriv ℝ j G (e y)‖ ≤ D j := by
  have one : ∀ j : ℕ, ∃ D, 0 ≤ D ∧ (j ≤ n → ∀ y ∈ S, ‖iteratedFDeriv ℝ j G (e y)‖ ≤ D) := fun j => by
    by_cases h : j ≤ n
    · have c : Continuous (iteratedFDeriv ℝ j G) := smooth.continuous_iteratedFDeriv (by exact_mod_cast (by omega : j ≤ n + 1))
      obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn (c.comp_continuousOn ce)
      exact ⟨|D|, abs_nonneg D, fun _ y hy => (hD y hy).trans (le_abs_self D)⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  choose D D0 hD using one
  exact ⟨D, D0, hD⟩

section
variable [DecidableEq ι]

/-- **The slopes between the orders `a` and `n + 1`, for all starts at once.** They add what the neighbours say, with one constant for all starts in `Z` and all moments. -/
theorem beside_orders [CompleteSpace W] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (Λ : F →L[ℝ] W →L[ℂ] W) (m : ℕ) {a n : ℕ} (an : a ≤ n + 1) (smooth : ContDiff ℝ (n + 1 : ℕ) G) {T R : ℝ} (R0 : 0 < R)
    {Z : Set P} (hZ : IsCompact Z) {e : P → ℝ → E} (ce : ContinuousOn (fun y : P × ℝ => e y.1 y.2) (Z ×ˢ Icc 0 T)) (ℓ : (ι → ℝ) →L[ℝ] E) {q p : P → ℝ → ι → ℝ} {M : P → ℝ → ι → ι → ℂ} {c : P → ℝ → ℂ} {A : P → ℝ → ℝ} :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, a + m ≤ l'.length → l'.length ≤ n + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ‖∫ x, ((front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • Λ (given G (e z s) (n + 1) (ℓ (x - q z s)) - given G (e z s) a (ℓ (x - q z s))) (Ψ x)‖ ≤ C / √K ^ a * B := by
  obtain ⟨D, D0, hD⟩ := slopes_on smooth (hZ.prod isCompact_Icc) ce
  have Λ0 : 0 ≤ ‖Λ‖ := norm_nonneg Λ
  have ℓ0 : 0 ≤ ‖ℓ‖ := norm_nonneg ℓ
  refine ⟨∑ j ∈ Finset.Ico a (n + 1), (Fintype.card ι : ℝ) ^ j * (‖Λ‖ * (D j * ‖ℓ‖ ^ j)), Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (mul_nonneg Λ0 (mul_nonneg (D0 j) (by positivity))), fun K K1 Ψ cΨ z hz s hs l hl B B0 hB => ?_⟩
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  have rK1 : 1 ≤ √K := Real.one_le_sqrt.mpr K1
  obtain ⟨f, hf⟩ : ∃ f : (ι → ℝ) → ℂ, f = fun x => (front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x) := ⟨_, rfl⟩
  have cf : Continuous f := by
    rw [hf]
    exact (Complex.continuous_ofReal.comp ((front_cont K l).comp (by fun_prop))).mul (packet_cont K R (q z) (p z) (M z) (c z) (A z) s)
  have kc : IsCompact (Metric.closedBall (q z s) |R|) := isCompact_closedBall _ _
  have zf : ∀ x ∉ Metric.closedBall (q z s) |R|, f x = 0 := fun x hx => by rw [hf]; beta_reduce; rw [packet_out R0 K (q z) (p z) (M z) (c z) (A z) s (ball_far R _ hx), mul_zero]
  have at_f : ∀ x, (front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x) = f x := fun x => by rw [hf]
  have turned : ∀ (j : ℕ) (x : ι → ℝ), (((1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G (e z s)) fun _ => ℓ x) = ((1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G (e z s)).compContinuousLinearMap (fun _ => ℓ) fun _ => x := fun j x => rfl
  simp only [at_f, between G _ _ an, add_sub_cancel_left, map_sum, ContinuousLinearMap.sum_apply, Finset.smul_sum, turned]
  have i₁ : ∀ j, Integrable fun x => f x • Λ (((1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G (e z s)).compContinuousLinearMap (fun _ => ℓ) fun _ => x - q z s) (Ψ x) := fun j => by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro kc fun x hx => by rw [zf x hx, zero_smul])
    have : Continuous fun x : ι → ℝ => ((1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G (e z s)).compContinuousLinearMap (fun _ => ℓ) fun _ => x - q z s := (ContinuousMultilinearMap.cont _).comp (continuous_pi fun _ => by fun_prop)
    exact cf.smul ((Λ.continuous.comp this).clm_apply cΨ)
  rw [integral_finset_sum _ fun j _ => i₁ j]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨ja, jn⟩ := Finset.mem_Ico.mp hj
  have b : ∀ r : Fin j → ι, ‖∫ x, (((∏ k, (x - q z s) (r k) : ℝ) : ℂ) * f x) • Ψ x‖ ≤ B / √K ^ a := fun r => by
    rw [hf]
    beta_reduce
    rw [beside_word K0]
    have len : (List.ofFn r ++ l).length = j + m := by rw [List.length_append, List.length_ofFn, hl]
    exact div_le_div₀ B0 (hB _ (by omega) (by omega)) (by positivity) (pow_le_pow_right₀ rK1 ja)
  refine (one_order kc cf zf cΨ (q z s) _ Λ b).trans ?_
  have n1 : ‖((1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G (e z s)).compContinuousLinearMap fun _ => ℓ‖ ≤ D j * ‖ℓ‖ ^ j := by
    refine (slope_norm _ ℓ).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hD j (by omega) (z, s) ⟨hz, hs⟩)
    rw [div_le_one (by positivity)]
    exact_mod_cast j.factorial_pos
  calc _ ≤ (Fintype.card ι : ℝ) ^ j * (‖Λ‖ * (D j * ‖ℓ‖ ^ j)) * (B / √K ^ a) := by gcongr
    _ = _ := by ring
end

/-- **What is beyond all these orders, for all starts at once.** -/
theorem beside_rest {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (Λ : F →L[ℝ] W →L[ℂ] W) (m : ℕ) {n : ℕ} (smooth : ContDiff ℝ (n + 1 : ℕ) G) {T R : ℝ} (R0 : 0 < R)
    {Z : Set P} (hZ : IsCompact Z) {e : P → ℝ → E} (ce : ContinuousOn (fun y : P × ℝ => e y.1 y.2) (Z ×ˢ Icc 0 T)) (ℓ : (ι → ℝ) →L[ℝ] E) {q p : P → ℝ → ι → ℝ} {M : P → ℝ → ι → ι → ℂ} {c : P → ℝ → ℂ} {A : P → ℝ → ℝ}
    (held : ∃ μ, 0 < μ ∧ ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ x : ι → ℝ, μ * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * (M z s i j).im * x j) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m →
      ‖∫ x, ((front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • Λ (G (e z s + ℓ (x - q z s)) - given G (e z s) (n + 1) (ℓ (x - q z s))) (Ψ x)‖ ≤ C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  obtain ⟨μ, μ0, held⟩ := held
  have tube' : IsCompact ((fun w : (P × ℝ) × (ι → ℝ) => e w.1.1 w.1.2 + ℓ w.2) '' ((Z ×ˢ Icc 0 T) ×ˢ Metric.closedBall (0 : ι → ℝ) |R|)) :=
    ((hZ.prod isCompact_Icc).prod (isCompact_closedBall _ _)).image_of_continuousOn ((ce.comp continuousOn_fst fun _ hp => hp.1).add (ℓ.continuous.comp continuous_snd).continuousOn)
  obtain ⟨L, L0, hL⟩ := orders_near smooth tube'
  have rm := Real.sqrt_pos.mpr μ0
  have Λ0 : 0 ≤ ‖Λ‖ := norm_nonneg Λ
  have ℓ0 : 0 ≤ ‖ℓ‖ := norm_nonneg ℓ
  refine ⟨‖Λ‖ * (L * ‖ℓ‖ ^ (n + 1)) * ((1 + (n + 1 + m).factorial) * (2 / √μ) ^ (n + 1 + m)), by positivity, fun K K1 Ψ cΨ z hz s hs l hl => ?_⟩
  have K0 : 0 < K := by linarith
  refine weigh (weight_cont K (q z) (M z) (c z) cΨ s) (fun x hx => ?_) fun x hx => by rw [packet_out R0 K (q z) (p z) (M z) (c z) (A z) s hx, mul_zero, zero_smul]
  have d : ‖G (e z s + ℓ (x - q z s)) - given G (e z s) (n + 1) (ℓ (x - q z s))‖ ≤ L * ‖ℓ‖ ^ (n + 1) * √(far (x - q z s)) ^ (n + 1) := by
    have := hL (e z s) (ℓ (x - q z s)) fun t ht => ⟨((z, s), t • (x - q z s)), ⟨⟨hz, hs⟩, ?_⟩, by simp⟩
    · refine this.trans ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_far _) ℓ0)) _) L0
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ((norm_le_far _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hx))
  have w := front_wave K1 R μ0 (q₀ := q z) (p := p z) (c := c z) (A := A z) (held z hz s hs) l (n + 1) x
  rw [hl] at w
  have l' : ‖Λ (G (e z s + ℓ (x - q z s)) - given G (e z s) (n + 1) (ℓ (x - q z s))) (Ψ x)‖ ≤ ‖Λ‖ * (L * ‖ℓ‖ ^ (n + 1) * √(far (x - q z s)) ^ (n + 1)) * ‖Ψ x‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left d Λ0)) (norm_nonneg _))
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ‖(front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)‖ := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; exact norm_nonneg _
  rw [norm_smul, ← hY]
  rw [← hY] at w
  obtain ⟨u, hu⟩ : ∃ u, u = √(far (x - q z s)) ^ (n + 1) := ⟨_, rfl⟩
  rw [← hu] at w l'
  obtain ⟨L', hL'⟩ : ∃ L', L' = L * ‖ℓ‖ ^ (n + 1) := ⟨_, rfl⟩
  have L0' : 0 ≤ L' := by rw [hL']; positivity
  rw [← hL'] at l' ⊢
  calc Y * ‖Λ (G (e z s + ℓ (x - q z s)) - given G (e z s) (n + 1) (ℓ (x - q z s))) (Ψ x)‖ ≤ Y * (‖Λ‖ * (L' * u) * ‖Ψ x‖) := mul_le_mul_of_nonneg_left l' Y0
    _ = ‖Λ‖ * L' * (Y * u) * ‖Ψ x‖ := by ring
    _ ≤ ‖Λ‖ * L' * ((1 + (n + 1 + m).factorial) * (2 / √μ) ^ (n + 1 + m) / √K ^ (n + 1) * (‖c z s‖ * Real.exp (-(K / 4 * hold (M z s) (x - q z s))))) * ‖Ψ x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w (mul_nonneg Λ0 L0')) (norm_nonneg _)
    _ = _ := by ring

/-- **What a smooth quantity adds near a history, for all starts at once.** -/
theorem beside_part [DecidableEq ι] [CompleteSpace W] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (Λ : F →L[ℝ] W →L[ℂ] W) (m : ℕ) {a n : ℕ} (an : a ≤ n + 1) (smooth : ContDiff ℝ (n + 1 : ℕ) G) {T R : ℝ} (R0 : 0 < R)
    {Z : Set P} (hZ : IsCompact Z) {e : P → ℝ → E} (ce : ContinuousOn (fun y : P × ℝ => e y.1 y.2) (Z ×ˢ Icc 0 T)) (ℓ : (ι → ℝ) →L[ℝ] E) {q p : P → ℝ → ι → ℝ} {M : P → ℝ → ι → ι → ℂ} {c : P → ℝ → ℂ} {A : P → ℝ → ℝ}
    (held : ∃ μ, 0 < μ ∧ ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ x : ι → ℝ, μ * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * (M z s i j).im * x j) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, a + m ≤ l'.length → l'.length ≤ n + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ‖∫ x, ((front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • Λ (G (e z s + ℓ (x - q z s)) - given G (e z s) a (ℓ (x - q z s))) (Ψ x)‖ ≤ C / √K ^ a * B + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  obtain ⟨C₁, C₁0, h₁⟩ := beside_orders Λ m an smooth R0 hZ ce ℓ (q := q) (p := p) (M := M) (c := c) (A := A)
  obtain ⟨C₂, C₂0, h₂⟩ := beside_rest Λ m smooth R0 hZ ce ℓ (q := q) (p := p) (M := M) (c := c) (A := A) held
  refine ⟨C₁ + C₂, by positivity, fun K K1 Ψ cΨ z hz s hs l hl B B0 hB => ?_⟩
  have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
  have small : ∀ {X : (ι → ℝ) → F}, Continuous X → Integrable fun x => ((front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • Λ (X x) (Ψ x) := fun cX => beside_adds R0 K (q z) (p z) (M z) (c z) (A z) s l ((Λ.continuous.comp cX).clm_apply cΨ)
  have g : ∀ m, Continuous fun x : ι → ℝ => given G (e z s) m (ℓ (x - q z s)) := fun m => (given_cont G (e z s) m).comp (by fun_prop)
  have g' : Continuous fun x : ι → ℝ => G (e z s + ℓ (x - q z s)) := smooth.continuous.comp (by fun_prop)
  have split : ∀ x, ((front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • Λ (G (e z s + ℓ (x - q z s)) - given G (e z s) a (ℓ (x - q z s))) (Ψ x)
      = ((front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • Λ (given G (e z s) (n + 1) (ℓ (x - q z s)) - given G (e z s) a (ℓ (x - q z s))) (Ψ x)
        + ((front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • Λ (G (e z s + ℓ (x - q z s)) - given G (e z s) (n + 1) (ℓ (x - q z s))) (Ψ x) := fun x => by
    rw [← smul_add, ← ContinuousLinearMap.add_apply, ← map_add]
    congr 3
    abel
  simp only [split]
  rw [integral_add (small ((g _).sub (g _))) (small (g'.sub (g _)))]
  have w0 := weight_nonneg K R (q z) (M z) (c z) Ψ s
  refine (norm_add_le _ _).trans ((add_le_add (h₁ K K1 Ψ cΨ z hz s hs l hl B B0 hB) (h₂ K K1 Ψ cΨ z hz s hs l hl)).trans ?_)
  have e1 : C₁ / √K ^ a ≤ (C₁ + C₂) / √K ^ a := by gcongr; linarith
  have e2 : C₂ / √K ^ (n + 1) ≤ (C₁ + C₂) / √K ^ (n + 1) := by gcongr; linarith
  gcongr

/-- **What is zero near the middle adds nothing at any order, for all starts at once.** `ρ` may also depend on `κ = K⁻¹`, on the start and on the moment. -/
theorem beside_rim (m n : ℕ) {T R : ℝ} (R0 : 0 < R) {Z : Set P} (hZ : IsCompact Z) {ρ : ℝ × (P × ℝ) × (ι → ℝ) → ℂ} (cρ : ContinuousOn ρ (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ)) (near : ∀ κ y x, far x ≤ R ^ 2 / 2 → ρ (κ, y, x) = 0) (out : ∀ κ y x, R ^ 2 ≤ far x → ρ (κ, y, x) = 0)
    {q p : P → ℝ → ι → ℝ} {M : P → ℝ → ι → ι → ℂ} {c : P → ℝ → ℂ} {A : P → ℝ → ℝ} (held : ∃ μ, 0 < μ ∧ ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ x : ι → ℝ, μ * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * (M z s i j).im * x j) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m →
      ‖∫ x, ((front K l (x - q z s) : ℂ) * ((starRingEnd ℂ) (c z s) * (Complex.exp (-(Complex.I * K * phase (A z s) (p z s) (fun i j => (starRingEnd ℂ) (M z s i j)) (x - q z s))) * ρ (K⁻¹, (z, s), x - q z s)))) • Ψ x‖ ≤ C / √K ^ n * weight K R (q z) (M z) (c z) Ψ s := by
  obtain ⟨μ, μ0, held⟩ := held
  have rm := Real.sqrt_pos.mpr μ0
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod ((hZ.prod isCompact_Icc).prod (isCompact_closedBall (0 : ι → ℝ) |R|))).exists_bound_of_continuousOn (cρ.mono (prod_mono_right (prod_mono_right (subset_univ _))))
  refine ⟨R ^ m * (|D| * (√2 / R) ^ (n + m) * ((1 + (n + m).factorial) * (2 / √μ) ^ (n + m))), by positivity, fun K K1 Ψ cΨ z hz s hs l hl => ?_⟩
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  refine weigh (weight_cont K (q z) (M z) (c z) cΨ s) (fun x hx => ?_) fun x hx => by rw [out _ _ _ hx.le]; simp
  have e := off_small (n + m) K0 R0 μ0 (c := (starRingEnd ℂ) (c z s)) (A := A z s) (p := p z s) (N := fun i j => (starRingEnd ℂ) (M z s i j)) (x := x - q z s) (e := ρ (K⁻¹, (z, s), x - q z s)) (D := |D|)
    (by rw [grip_hold]; exact held z hz s hs _) (abs_nonneg D) (near _ _ _) (out _ _ _) fun h => (hD _ ⟨⟨by positivity, inv_le_one_of_one_le₀ K1⟩, ⟨hz, hs⟩, by
      rw [mem_closedBall_zero_iff]
      exact (norm_le_far _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h)⟩).trans (le_abs_self D)
  rw [Complex.norm_conj, grip_hold] at e
  have uR : √(far (x - q z s)) ≤ R := by rw [← Real.sqrt_sq R0.le]; exact Real.sqrt_le_sqrt hx
  have f : ‖(front K l (x - q z s) : ℂ)‖ ≤ √K ^ m * R ^ m := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (front_le K0.le _ l).trans ?_
    rw [hl]
    gcongr
  rw [norm_smul, norm_mul]
  calc _ ≤ √K ^ m * R ^ m * (|D| * (√2 / R) ^ (n + m) * ((1 + (n + m).factorial) * (2 / √μ) ^ (n + m) / √K ^ (n + m)) * (‖c z s‖ * Real.exp (-(K / 4 * hold (M z s) (x - q z s))))) * ‖Ψ x‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul f e (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = _ := by rw [pow_add (√K) n]; field_simp

omit [TopologicalSpace P] in
/-- **The neighbours are never larger than the weight of the whole state near the place**, with one constant for all starts. -/
theorem beside_le (m : ℕ) {T R : ℝ} (R0 : 0 < R) {Z : Set P} {q p : P → ℝ → ι → ℝ} {M : P → ℝ → ι → ι → ℂ} {c : P → ℝ → ℂ} {A : P → ℝ → ℝ} (held : ∃ μ, 0 < μ ∧ ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ x : ι → ℝ, μ * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * (M z s i j).im * x j) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l‖ ≤ C * weight K R (q z) (M z) (c z) Ψ s := by
  obtain ⟨μ, μ0, held⟩ := held
  have rm := Real.sqrt_pos.mpr μ0
  refine ⟨(1 + (0 + m).factorial) * (2 / √μ) ^ (0 + m), by positivity, fun K K1 Ψ cΨ z hz s hs l hl => ?_⟩
  refine weigh (weight_cont K (q z) (M z) (c z) cΨ s) (fun x _ => ?_) fun x hx => by rw [packet_out R0 K (q z) (p z) (M z) (c z) (A z) s hx, mul_zero, zero_smul]
  have w := front_wave K1 R μ0 (q₀ := q z) (p := p z) (c := c z) (A := A z) (held z hz s hs) l 0 x
  rw [pow_zero, pow_zero, mul_one, div_one, hl] at w
  rw [norm_smul]
  calc _ ≤ _ := mul_le_mul_of_nonneg_right w (norm_nonneg _)
    _ = _ := by ring

/-- One number for all lengths up to `m`, from one number for each length. -/
theorem upto {X : ℕ → ℝ → Prop} (mono : ∀ j C C', C ≤ C' → X j C → X j C') (h : ∀ j, ∃ C, 0 ≤ C ∧ X j C) (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ j ≤ m, X j C := by
  choose C C0 hC using h
  refine ⟨∑ j ∈ Finset.range (m + 1), C j, Finset.sum_nonneg fun j _ => C0 j, fun j hj => mono j _ _ ?_ (hC j)⟩
  exact Finset.single_le_sum (f := C) (fun j _ => C0 j) (Finset.mem_range.mpr (by omega))

/-- **The crude bound.** Every neighbour with at most `m` distances is at most `C` times the weight of the state near the place, with one `C` for all starts in `Z` and all moments. -/
theorem neighbours_le {L : Law ι W} {T : ℝ} {Z : Set P} {q p : P → ℝ → ι → ℝ} {M : P → ℝ → ι → ι → ℂ} {c : P → ℝ → ℂ} {A : P → ℝ → ℝ} [DecidableEq ι] (fl : Flows L T Z q p M c A) {R : ℝ} (R0 : 0 < R) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l‖ ≤ C * weight K R (q z) (M z) (c z) Ψ s := by
  obtain ⟨C, C0, h⟩ := upto (X := fun j C => ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = j → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l‖ ≤ C * weight K R (q z) (M z) (c z) Ψ s)
    (fun j C C' le h K K1 Ψ cΨ z hz s hs l hl => (h K K1 Ψ cΨ z hz s hs l hl).trans (mul_le_mul_of_nonneg_right le (weight_nonneg K R (q z) (M z) (c z) Ψ s)))
    (fun j => beside_le (W := W) j R0 (q := q) (p := p) (c := c) (A := A) fl.held) m
  exact ⟨C, C0, fun K K1 Ψ cΨ z hz s hs l hl => h l.length hl K K1 Ψ cΨ z hz s hs l rfl⟩
end

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Anytime Anyfront Manystarts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [Fintype ι] in
theorem front₁_nil (K : ℝ) (j : ι) (x : ι → ℝ) : front₁ K [] j x = 0 := by simp [front₁]

omit [Fintype ι] in
/-- The slope of a product of distances, if one more distance stands in front. -/
theorem front₁_cons (K : ℝ) (i : ι) (l : List ι) (j : ι) (x : ι → ℝ) : front₁ K (i :: l) j x = √K * along j i * front K l x + √K * x i * front₁ K l j x := by
  have s : front₁ K (i :: l) j x = √K * (along j i * front K l x + ∑ k : Fin l.length, along j (l.get k) * (√K * x i * front K (l.eraseIdx k) x)) := by
    rw [front₁]
    congr 1
    refine (Fin.sum_univ_succ (n := l.length) _).trans ?_
    congr 1
  rw [s, front₁]
  simp only [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ => by ring

/-- **How a product of distances changes along a path.** -/
theorem front_path (K : ℝ) : ∀ (l : List ι) {x : ℝ → ι → ℝ} {y : ι → ℝ} {s : ℝ}, (∀ i, HasDerivAt (fun s => x s i) (y i) s) → HasDerivAt (fun s => front K l (x s)) (∑ j, front₁ K l j (x s) * y j) s
  | [], x, y, s, _ => by
    have e : (fun s => front K ([] : List ι) (x s)) = fun _ => (1 : ℝ) := funext fun s => front_nil K (x s)
    rw [e]
    simpa [front₁_nil] using hasDerivAt_const s (1 : ℝ)
  | i :: l, x, y, s, d => by
    have h := front_path K l d
    have e : (fun s => front K (i :: l) (x s)) = fun s => √K * x s i * front K l (x s) := funext fun s => front_cons K i l (x s)
    rw [e]
    refine (((d i).const_mul √K).mul h).congr_deriv ?_
    simp only [front₁_cons, add_mul, Finset.sum_add_distrib]
    have one : ∑ j, √K * along j i * front K l (x s) * y j = √K * y i * front K l (x s) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [along_other hj.symm]; ring) fun h => absurd (Finset.mem_univ _) h, along_self]
      ring
    rw [one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The packet times some distances, as one looks with it. -/
noncomputable def wide (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (l : List ι) (s : ℝ) (x : ι → ℝ) : ℂ := (front K l (x - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s x)
/-- Its slope along the history. -/
noncomputable def wide' (L : Law ι W) (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (l : List ι) (s : ℝ) (x : ι → ℝ) : ℂ :=
  (front K l (x - q₀ s) : ℂ) * moves' L K R q₀ p M c A s x + ((-∑ i, front₁ K l i (x - q₀ s) * speed L (p s) (q₀ s) i : ℝ) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s x)

/-- **The packet times some distances is a good wave to look with.** No slopes in the heavy variables are asked for here. -/
theorem looks_wide {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T R : ℝ} (R0 : 0 < R) (K : ℝ) {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) (l : List ι) :
    Manyheavy.Look T (tube T R q₀) 0 (wide K R q₀ p M c A l) (wide' L K R q₀ p M c A l) 0 0 := by
  have lk := looks o R0 K y g
  have cx : ContinuousOn (fun z : ℝ × (ι → ℝ) => z.2 - q₀ z.1) (Icc 0 T ×ˢ univ) := continuousOn_snd.sub (first y.cont)
  have cF : ContinuousOn (fun z : ℝ × (ι → ℝ) => (front K l (z.2 - q₀ z.1) : ℂ)) (Icc 0 T ×ˢ univ) := (Complex.continuous_ofReal.comp (front_cont K l)).comp_continuousOn cx
  have sp : ∀ i, ContinuousOn (fun z : ℝ × (ι → ℝ) => speed L (p z.1) (q₀ z.1) i) (Icc 0 T ×ˢ univ) := fun i => first (((slopes_cont o).2.1 i).comp_continuousOn (y.cont.prodMk y.cont_p))
  have cF₁ : ContinuousOn (fun z : ℝ × (ι → ℝ) => ((-∑ i, front₁ K l i (z.2 - q₀ z.1) * speed L (p z.1) (q₀ z.1) i : ℝ) : ℂ)) (Icc 0 T ×ˢ univ) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_finset_sum _ fun i _ => ((front₁_cont K l i).comp_continuousOn cx).mul (sp i)).neg
  refine ⟨lk.bounded, cF.mul lk.cont, (cF.mul lk.cont').add (cF₁.mul lk.cont), fun _ => continuousOn_const, fun _ => continuousOn_const, fun s hs x hx => ?_, fun s hs x hx => ?_, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun s hs x => ?_, fun i s hs x => ?_, fun i s hs x => ?_⟩
  · rw [wide, lk.zero s hs x hx, mul_zero]
  · rw [wide', lk.zero' s hs x hx, lk.zero s hs x hx, mul_zero, mul_zero, add_zero]
  · have d := front_path K l (x := fun s => x - q₀ s) (y := fun i => -speed L (p s) (q₀ s) i) (s := s) fun i => (y.goes s hs i).const_sub (x i)
    refine (d.ofReal_comp.mul (lk.moves s hs x)).congr_deriv ?_
    rw [wide']
    simp only [mul_neg, Finset.sum_neg_distrib]
    ring
  · show HasDerivAt (fun t : ℝ => wide K R q₀ p M c A l s (x + t • (0 : ι → ℝ))) 0 0
    simp only [smul_zero, add_zero]
    exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

/-- **The slope of a neighbour along the history**, as a sum over the heavy variables. -/
theorem beside_moves [CompleteSpace W] {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T R : ℝ} (R0 : 0 < R) (K : ℝ) {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) (l : List ι)
    {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) {s : ℝ} (hs : s ∈ Ioo 0 T) : HasDerivAt (fun s => beside K R q₀ p M c A Ψ s l) (∫ x, wide' L K R q₀ p M c A l s x • Ψ x) s :=
  seen_moves (looks_wide o R0 K y g l) cΨ hs

/-- **A neighbour changes continuously along the history.** -/
theorem beside_cont {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T R : ℝ} (R0 : 0 < R) (K : ℝ) {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) (l : List ι)
    {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) : ContinuousOn (fun s => beside K R q₀ p M c A Ψ s l) (Icc 0 T) :=
  have lk := looks_wide o R0 K y g l
  smooth_sum lk.bounded lk.cont lk.zero cΨ
end

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Anytime Anyfront Anytrue Manystarts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- What keeps a neighbour from following the equation of the heavy variables, at one point: the parts with all distances, with one distance less and with two distances less. -/
noncomputable def parts (L : Law ι W) (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (l : List ι) (s : ℝ) (q : ι → ℝ) : ℂ :=
  ((((-(Complex.I * K / 2) * ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q) * (around L ((q₀ s, p s, bar (M s)), q - q₀ s) - given (around L) (here q₀ p M s) 3 (away ι (q - q₀ s))))
    + 1 / 2 * ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q) * (beneath L ((q₀ s, p s, bar (M s)), q - q₀ s) - given (beneath L) (here q₀ p M s) 1 (away ι (q - q₀ s)))))
    + Complex.I * (K : ℂ)⁻¹ / 2 * ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q) * (L.tail (q₀ s + (q - q₀ s)) : ℂ)))
    + (front K l (q - q₀ s) : ℂ) * ((starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))) * hem L R q₀ p M (K⁻¹, s, q - q₀ s))))
    + (√K : ℂ) * ∑ j : Fin l.length, (((front K (l.eraseIdx j) (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q) * (drift L (l.get j) ((q₀ s, p s, bar (M s)), q - q₀ s) - (speed L (p s) (q₀ s) (l.get j) : ℂ))
      + Complex.I * (K : ℂ)⁻¹ / 2 * ((front K (l.eraseIdx j) (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q) * (L.first (q₀ s + (q - q₀ s)) (l.get j) : ℂ)))
      + Complex.I * (K : ℂ)⁻¹ / 2 * ((front K (l.eraseIdx j) (q - q₀ s) : ℂ) * ((starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))) * laps L R q₀ (l.get j) (K⁻¹, s, q - q₀ s))))))
    + Complex.I / 2 * ∑ j : Fin l.length, ∑ j' : Fin (l.eraseIdx j).length, (front K ((l.eraseIdx j).eraseIdx j') (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q) * (L.metric (q₀ s + (q - q₀ s)) (l.get j) ((l.eraseIdx j).get j') : ℂ)

/-- The algebra of one summand with one distance less. -/
theorem alg_one (K κ Fk w D sp f c E lap : ℂ) (hK : K * κ = 1) :
    Fk * w * (D - sp) + Complex.I * κ / 2 * (Fk * w * f) + Complex.I * κ / 2 * (Fk * (c * (E * lap)))
      = Complex.I * K / 2 * (Fk * (w * (-(2 * Complex.I * κ) * D + κ ^ 2 * f) + c * (E * (κ ^ 2 * lap)))) - Fk * sp * w := by
  linear_combination (Fk * w * D) * Complex.I_sq + (Complex.I ^ 2 * Fk * w * D - Complex.I * κ / 2 * (Fk * w * f + Fk * c * E * lap)) * hK

/-- **The slope of the packet times some distances, and the equation turned around, at one point.** This is exact. -/
theorem change_point {L : Law ι W} {n : ℕ} (o : L.Smooth n) {K : ℝ} (K0 : 0 < K) (R : ℝ) {T : ℝ} {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) (s : ℝ) (l : List ι) (q : ι → ℝ) :
    wide' L K R q₀ p M c A l s q + Complex.I * K / 2 * turn L K (fun q => (front K l (q - q₀ s) : ℂ) * wave K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) (q - q₀ s))
        (fun i q => (front₁ K l i (q - q₀ s) : ℂ) * wave K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) (q - q₀ s) + (front K l (q - q₀ s) : ℂ) * wave₁ K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) i (q - q₀ s))
        (fun i j q => ((front₂ K l i j (q - q₀ s) : ℂ) * wave K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) (q - q₀ s) + (front₁ K l i (q - q₀ s) : ℂ) * wave₁ K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) j (q - q₀ s))
          + ((front₁ K l j (q - q₀ s) : ℂ) * wave₁ K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) i (q - q₀ s) + (front K l (q - q₀ s) : ℂ) * mixed K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) i j (q - q₀ s))) q
      = parts L K R q₀ p M c A l s q := by
  have K1 : (K : ℂ) ≠ 0 := by exact_mod_cast K0.ne'
  have back : q₀ s + (q - q₀ s) = q := add_sub_cancel _ _
  have bar' : (fun i j => (starRingEnd ℂ) (M s i j)) = bar (M s) := rfl
  have m : (starRingEnd ℂ) (packet K R q₀ p M c A s q) = wave K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) (q - q₀ s) := mirror K R q₀ p M c A s q
  have same : (fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q)) = fun q => wave K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) (q - q₀ s) := funext fun q => mirror K R q₀ p M c A s q
  have rp := rest_parts o K0.ne' R g s q
  have tw := turn_wave L K0.ne' R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) (q₀ s) q
  have rp' : moves' L K R q₀ p M c A s q + Complex.I * K / 2 * turn L K (fun q => wave K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) (q - q₀ s)) (fun i q => wave₁ K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) i (q - q₀ s)) (fun i j q => mixed K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) i j (q - q₀ s)) q
      = (starRingEnd ℂ) (packet K R q₀ p M c A s q) * (-(Complex.I * K / 2) * (around L (here q₀ p M s + away ι (q - q₀ s)) - given (around L) (here q₀ p M s) 3 (away ι (q - q₀ s)))
          + 1 / 2 * (beneath L (here q₀ p M s + away ι (q - q₀ s)) - given (beneath L) (here q₀ p M s) 1 (away ι (q - q₀ s))) + Complex.I * (K : ℂ)⁻¹ / 2 * L.tail q)
        + (starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))) * hem L R q₀ p M (K⁻¹, s, q - q₀ s)) := by
    rw [← same]
    exact rp
  have cast : ((-∑ i, front₁ K l i (q - q₀ s) * speed L (p s) (q₀ s) i : ℝ) : ℂ) = -(√K * ∑ k : Fin l.length, (front K (l.eraseIdx k) (q - q₀ s) : ℂ) * (speed L (p s) (q₀ s) (l.get k) : ℂ)) := by
    push_cast
    rw [pick K l (q - q₀ s) fun i => (speed L (p s) (q₀ s) i : ℂ)]
  rw [wide', turn_front o.even K0 R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) (q₀ s) l q, cast, parts]
  rw [here_away] at rp'
  simp only [drift, laps, back, bar', m] at rp' ⊢
  rw [tw] at rp'
  have Kκ : (K : ℂ) * (K : ℂ)⁻¹ = 1 := mul_inv_cancel₀ K1
  set w := wave K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) (q - q₀ s)
  set E := Complex.exp (-(Complex.I * K * phase (A s) (p s) (bar (M s)) (q - q₀ s)))
  set P := pace (p s) (bar (M s)) (q - q₀ s)
  have e₁ : ∑ k : Fin l.length, ((front K (l.eraseIdx k) (q - q₀ s) : ℂ) * w * (∑ j, (L.metric q (l.get k) j : ℂ) * P j + (L.shift q (l.get k) : ℂ) - (speed L (p s) (q₀ s) (l.get k) : ℂ))
        + Complex.I * (K : ℂ)⁻¹ / 2 * ((front K (l.eraseIdx k) (q - q₀ s) : ℂ) * w * (L.first q (l.get k) : ℂ))
        + Complex.I * (K : ℂ)⁻¹ / 2 * ((front K (l.eraseIdx k) (q - q₀ s) : ℂ) * ((starRingEnd ℂ) (c s) * (E * lap L R (l.get k) q (q - q₀ s)))))
      = Complex.I * K / 2 * ∑ k : Fin l.length, (front K (l.eraseIdx k) (q - q₀ s) : ℂ) * (w * (-(2 * Complex.I * (K : ℂ)⁻¹) * (∑ j, (L.metric q (l.get k) j : ℂ) * P j + (L.shift q (l.get k) : ℂ)) + (K : ℂ)⁻¹ ^ 2 * (L.first q (l.get k) : ℂ))
          + (starRingEnd ℂ) (c s) * (E * ((K : ℂ)⁻¹ ^ 2 * lap L R (l.get k) q (q - q₀ s))))
        - (∑ k : Fin l.length, (front K (l.eraseIdx k) (q - q₀ s) : ℂ) * (speed L (p s) (q₀ s) (l.get k) : ℂ)) * w := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => alg_one _ _ _ _ _ _ _ _ _ _ Kκ
  have e₂ : ∑ k : Fin l.length, ∑ k' : Fin (l.eraseIdx k).length, (front K ((l.eraseIdx k).eraseIdx k') (q - q₀ s) : ℂ) * w * (L.metric q (l.get k) ((l.eraseIdx k).get k') : ℂ)
      = (K : ℂ) * (K : ℂ)⁻¹ * ∑ k : Fin l.length, ∑ k' : Fin (l.eraseIdx k).length, (front K ((l.eraseIdx k).eraseIdx k') (q - q₀ s) : ℂ) * ((L.metric q (l.get k) ((l.eraseIdx k).get k') : ℂ) * w) := by
    rw [Kκ, one_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
  linear_combination (front K l (q - q₀ s) : ℂ) * rp' - (√K : ℂ) * e₁ - Complex.I / 2 * e₂

/-- What keeps a neighbour from following the equation of the content, summed: the same parts as in `parts`, each seen by the state. -/
noncomputable def rests (L : Law ι W) (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (Ψ : (ι → ℝ) → W) (s : ℝ) (l : List ι) : W :=
  ((((((-(Complex.I * K / 2)) • thru K R q₀ p M c A Ψ s l (fun w => around L w - given (around L) (here q₀ p M s) 3 (away ι w.2))
    + (1 / 2 : ℂ) • thru K R q₀ p M c A Ψ s l (fun w => beneath L w - given (beneath L) (here q₀ p M s) 1 (away ι w.2)))
    + (Complex.I * (K : ℂ)⁻¹ / 2) • thru K R q₀ p M c A Ψ s l (fun w => (L.tail (w.1.1 + w.2) : ℂ)))
    + border K q₀ p M c A Ψ s l (hem L R q₀ p M))
    + (√K : ℂ) • ∑ j : Fin l.length, ((thru K R q₀ p M c A Ψ s (l.eraseIdx j) (fun w => drift L (l.get j) w - (speed L (p s) (q₀ s) (l.get j) : ℂ))
      + (Complex.I * (K : ℂ)⁻¹ / 2) • thru K R q₀ p M c A Ψ s (l.eraseIdx j) (fun w => (L.first (w.1.1 + w.2) (l.get j) : ℂ)))
      + (Complex.I * (K : ℂ)⁻¹ / 2) • border K q₀ p M c A Ψ s (l.eraseIdx j) (laps L R q₀ (l.get j))))
    + (Complex.I / 2 : ℂ) • ∑ j : Fin l.length, ∑ j' : Fin (l.eraseIdx j).length, thru K R q₀ p M c A Ψ s ((l.eraseIdx j).eraseIdx j') (fun w => (L.metric (w.1.1 + w.2) (l.get j) ((l.eraseIdx j).get j') : ℂ)))

/-- The parts can be summed, and their sum is `rests`. -/
theorem parts_adds {L : Law ι W} {n : ℕ} (o : L.Smooth n) {K : ℝ} (K1 : 1 ≤ K) {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A)
    {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) {s : ℝ} (hs : s ∈ Icc 0 T) (l : List ι) : Adds Ψ (parts L K R q₀ p M c A l s) (rests L K R q₀ p M c A Ψ s l) := by
  have k : Anytrue.Look T q₀ p M := Anytrue.Look.of y g
  have re : ∀ {f : (ι → ℝ) → ℝ}, Continuous f → Continuous fun z : Now ι × (ι → ℝ) => (f (z.1.1 + z.2) : ℂ) := fun cf => Complex.continuous_ofReal.comp (cf.comp (by fun_prop))
  have t := fun l {G : Now ι × (ι → ℝ) → ℂ} (cG : Continuous G) => thru_adds R0 K q₀ p M c A cΨ s l cG
  have b := fun l {ρ : ℝ × ℝ × (ι → ℝ) → ℂ} (cρ : ContinuousOn ρ (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ)) (out : ∀ κ s x, R ^ 2 ≤ far x → ρ (κ, s, x) = 0) => border_adds K1 q₀ p M c A cΨ hs l cρ out
  have ca : Continuous fun w : Now ι × (ι → ℝ) => away ι w.2 := (away ι).continuous.comp continuous_snd
  have h₁ := t l (G := fun w => around L w - given (around L) (here q₀ p M s) 3 (away ι w.2)) ((around_smooth o).continuous.sub ((given_cont _ _ _).comp ca))
  have h₂ := t l (G := fun w => beneath L w - given (beneath L) (here q₀ p M s) 1 (away ι w.2)) ((beneath_smooth o).continuous.sub ((given_cont _ _ _).comp ca))
  have h₃ := t l (G := fun z => (L.tail (z.1.1 + z.2) : ℂ)) (re o.tail.continuous)
  have h₄ := b l (hem_cont (R := R) o y g) fun κ s x h => hem_zero L R q₀ p M κ s (cut_far R0 h).2.1 (cut_far R0 h).2.2
  have d₁ := fun j : Fin l.length => t (l.eraseIdx j) (G := fun w => drift L (l.get j) w - (speed L (p s) (q₀ s) (l.get j) : ℂ)) ((drift_smooth o (l.get j)).continuous.sub continuous_const)
  have d₂ := fun j : Fin l.length => t (l.eraseIdx j) (G := fun z => (L.first (z.1.1 + z.2) (l.get j) : ℂ)) (re (o.first (l.get j)).continuous)
  have d₃ := fun j : Fin l.length => b (l.eraseIdx j) (laps_cont (R := R) o k (l.get j)) fun κ s x h => laps_zero L R q₀ (l.get j) κ s (cut_far R0 h).2.1
  have gg := fun (j : Fin l.length) (j' : Fin (l.eraseIdx j).length) => t ((l.eraseIdx j).eraseIdx j') (G := fun z => (L.metric (z.1.1 + z.2) (l.get j) ((l.eraseIdx j).get j') : ℂ)) (re (o.metric _ _).continuous)
  exact (((((h₁.mul (-(Complex.I * K / 2))).add (h₂.mul (1 / 2))).add (h₃.mul (Complex.I * (K : ℂ)⁻¹ / 2))).add h₄).add
    ((Adds.sum fun j => ((d₁ j).add ((d₂ j).mul (Complex.I * (K : ℂ)⁻¹ / 2))).add ((d₃ j).mul (Complex.I * (K : ℂ)⁻¹ / 2))).mul (√K : ℂ))).add ((Adds.sum fun j => Adds.sum fun j' => gg j j').mul (Complex.I / 2))

variable [CompleteSpace W]

/-- **The change of a neighbour, exactly.** The slope of a neighbour along the history, plus the energy that the content has on the history, is the part in which the energy is not the one on the history, plus `rests`. -/
theorem change {L : Law ι W} {n : ℕ} (o : L.Smooth n) {K : ℝ} (K1 : 1 ≤ K) {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A)
    {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) (so : Obeys L K (tube T R q₀) Ψ) {s : ℝ} (hs : s ∈ Icc 0 T) (l : List ι) :
    (∫ x, wide' L K R q₀ p M c A l s x • Ψ x) + Complex.I • L.energy (q₀ s) (beside K R q₀ p M c A Ψ s l)
      = -(Complex.I • ∫ q, ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • (L.energy q (Ψ q) - L.energy (q₀ s) (Ψ q))) + rests L K R q₀ p M c A Ψ s l := by
  have K0 : 0 < K := by linarith
  have k : Anytrue.Look T q₀ p M := Anytrue.Look.of y g
  have lk := looks_wide (M := M) (c := c) (A := A) o R0 K y g l
  have te := times (wave_tests R0 K ((starRingEnd ℂ) (c s)) (A s) k hs) (φ := fun q => (front K l (q - q₀ s) : ℂ)) (φ₁ := fun i q => (front₁ K l i (q - q₀ s) : ℂ)) (φ₂ := fun i j q => (front₂ K l i j (q - q₀ s) : ℂ))
    (Complex.continuous_ofReal.comp ((front_cont K l).comp (by fun_prop))) (fun i => Complex.continuous_ofReal.comp ((front₁_cont K l i).comp (by fun_prop))) (fun i j => Complex.continuous_ofReal.comp ((front₂_cont K l i j).comp (by fun_prop)))
    (fun i => slope_from (front_slope K i l) (q₀ s)) (fun i j => slope_from (front_slope₂ K l i j) (q₀ s))
  have eq := so _ _ _ te
  have small : ∀ {f : (ι → ℝ) → W}, Continuous f → (∀ q ∉ tube T R q₀, f q = 0) → Integrable f := fun cf zf => cf.integrable_of_hasCompactSupport (HasCompactSupport.intro lk.bounded zf)
  have AW : Adds Ψ (wide' L K R q₀ p M c A l s) (∫ x, wide' L K R q₀ p M c A l s x • Ψ x) := ⟨small ((slice lk.cont' hs).smul cΨ) fun q hq => by rw [lk.zero' s hs q hq, zero_smul], rfl⟩
  have AT := Adds.mul (Ψ := Ψ) ⟨small ((turn_cont o K te).smul cΨ) fun q hq => by rw [turn_out L K te hq, zero_smul], eq⟩ (Complex.I * K / 2)
  have AP := parts_adds o K1 R0 y g cΨ hs l
  have m : ∀ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) = wave K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) (q - q₀ s) := fun q => mirror K R q₀ p M c A s q
  have key : rests L K R q₀ p M c A Ψ s l = (∫ x, wide' L K R q₀ p M c A l s x • Ψ x) + (Complex.I * K / 2) • ((2 * (K : ℂ)⁻¹) • ∫ q, ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • L.energy q (Ψ q)) := by
    simp only [m]
    rw [← AP.2, ← (AW.add AT).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    beta_reduce
    rw [← change_point o K0 R g s l q]
  have i₁ := beside_adds R0 K q₀ p M c A s l (o.energy.continuous.clm_apply cΨ)
  have i₂ := beside_adds R0 K q₀ p M c A s l cΨ
  have i₃ : Integrable fun q => L.energy (q₀ s) (((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q) := (L.energy (q₀ s)).integrable_comp i₂
  have sum : ∫ q, ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • (L.energy q (Ψ q) - L.energy (q₀ s) (Ψ q))
      = (∫ q, ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • L.energy q (Ψ q)) - L.energy (q₀ s) (beside K R q₀ p M c A Ψ s l) := by
    rw [beside, ← ContinuousLinearMap.integral_comp_comm _ i₂, ← integral_sub i₁ i₃]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [smul_sub, map_smul]
  have K1' : (K : ℂ) ≠ 0 := by exact_mod_cast K0.ne'
  have : Complex.I * K / 2 * (2 * (K : ℂ)⁻¹) = Complex.I := by field_simp
  rw [key, sum, smul_smul, this, smul_sub]
  abel
end

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Anytime Anyfront Anytrue Manystarts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {P : Type*} [TopologicalSpace P]

/-- One number for all members of a finite family, from one number for each member. -/
theorem over {α : Type*} [Fintype α] {X : α → ℝ → Prop} (mono : ∀ i C C', C ≤ C' → X i C → X i C') (h : ∀ i, ∃ C, 0 ≤ C ∧ X i C) : ∃ C, 0 ≤ C ∧ ∀ i, X i C := by
  choose C C0 hC using h
  exact ⟨∑ i, C i, Finset.sum_nonneg fun i _ => C0 i, fun i => mono i _ _ (Finset.single_le_sum (f := C) (fun j _ => C0 j) (Finset.mem_univ i)) (hC i)⟩

omit [Fintype ι] [DecidableEq ι] [TopologicalSpace P] in
theorem given_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (q x : E) : given G q 0 x = 0 := by
  simp [given]

omit [Fintype ι] [DecidableEq ι] [TopologicalSpace P] in
theorem given_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (q x : E) : given G q 1 x = G q := by
  rw [given, Finset.sum_range_one, iteratedFDeriv_zero_apply, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]

omit [DecidableEq ι] in
/-- The value of the slope of a distance at the history is the speed of the history. -/
theorem drift_one (L : Law ι W) (i : ι) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (s : ℝ) (x : Now ι × (ι → ℝ)) : given (drift L i) (here q₀ p M s) 1 x = (speed L (p s) (q₀ s) i : ℂ) := by
  rw [given_one]
  have e : pace (p s) (bar (M s)) 0 = fun i => (p s i : ℂ) := funext fun i => by simp [pace, bend]
  simp only [here, drift, add_zero, e, speed]
  push_cast
  rfl

/-- The place, the momentum and the width of all histories are continuous together. -/
theorem here_on {L : Law ι W} {T : ℝ} {Z : Set P} {q p : P → ℝ → ι → ℝ} {M : P → ℝ → ι → ι → ℂ} {c : P → ℝ → ℂ} {A : P → ℝ → ℝ} (fl : Flows L T Z q p M c A) :
    ContinuousOn (fun y : P × ℝ => here (q y.1) (p y.1) (M y.1) y.2) (Z ×ˢ Icc 0 T) :=
  (fl.place.prodMk (fl.push.prodMk (bar_cont.comp_continuousOn fl.width))).prodMk continuousOn_const

/-- **Two levels.** The same as `beside_part`, with the first order that is left apart from the higher ones: the first is `1 / √K ^ a` times the neighbours with exactly `a` more distances, the higher ones have one more `1 / √K`. -/
theorem beside_two [CompleteSpace W] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (Λ : F →L[ℝ] W →L[ℂ] W) (m : ℕ) {a n : ℕ} (an : a ≤ n) (smooth : ContDiff ℝ (n + 1 : ℕ) G) {T R : ℝ} (R0 : 0 < R)
    {Z : Set P} (hZ : IsCompact Z) {e : P → ℝ → E} (ce : ContinuousOn (fun y : P × ℝ => e y.1 y.2) (Z ×ˢ Icc 0 T)) (ℓ : (ι → ℝ) →L[ℝ] E) {q p : P → ℝ → ι → ℝ} {M : P → ℝ → ι → ι → ℂ} {c : P → ℝ → ℂ} {A : P → ℝ → ℝ}
    (held : ∃ μ, 0 < μ ∧ ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ x : ι → ℝ, μ * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * (M z s i j).im * x j) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length = a + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ∀ B', 0 ≤ B' → (∀ l' : List ι, a + 1 + m ≤ l'.length → l'.length ≤ n + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B') →
      ‖∫ x, ((front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • Λ (G (e z s + ℓ (x - q z s)) - given G (e z s) a (ℓ (x - q z s))) (Ψ x)‖
        ≤ C / √K ^ a * B + C / √K ^ (a + 1) * B' + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  have sm : ContDiff ℝ (a + 1 : ℕ) G := smooth.of_le (by exact_mod_cast (by omega : a + 1 ≤ n + 1))
  obtain ⟨C₁, C₁0, h₁⟩ := beside_orders Λ m (a := a) (n := a) (by omega) sm R0 hZ ce ℓ (q := q) (p := p) (M := M) (c := c) (A := A)
  obtain ⟨C₂, C₂0, h₂⟩ := beside_part Λ m (a := a + 1) (n := n) (by omega) smooth R0 hZ ce ℓ (q := q) (p := p) (M := M) (c := c) (A := A) held
  refine ⟨C₁ + C₂, by positivity, fun K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB' => ?_⟩
  have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
  have small : ∀ {X : (ι → ℝ) → F}, Continuous X → Integrable fun x => ((front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • Λ (X x) (Ψ x) := fun cX => beside_adds R0 K (q z) (p z) (M z) (c z) (A z) s l ((Λ.continuous.comp cX).clm_apply cΨ)
  have g : ∀ m, Continuous fun x : ι → ℝ => given G (e z s) m (ℓ (x - q z s)) := fun m => (given_cont G (e z s) m).comp (by fun_prop)
  have g' : Continuous fun x : ι → ℝ => G (e z s + ℓ (x - q z s)) := smooth.continuous.comp (by fun_prop)
  have split : ∀ x, ((front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • Λ (G (e z s + ℓ (x - q z s)) - given G (e z s) a (ℓ (x - q z s))) (Ψ x)
      = ((front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • Λ (given G (e z s) (a + 1) (ℓ (x - q z s)) - given G (e z s) a (ℓ (x - q z s))) (Ψ x)
        + ((front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • Λ (G (e z s + ℓ (x - q z s)) - given G (e z s) (a + 1) (ℓ (x - q z s))) (Ψ x) := fun x => by
    rw [← smul_add, ← ContinuousLinearMap.add_apply, ← map_add]
    congr 3
    abel
  simp only [split]
  rw [integral_add (small ((g _).sub (g _))) (small (g'.sub (g _)))]
  have w0 := weight_nonneg K R (q z) (M z) (c z) Ψ s
  refine (norm_add_le _ _).trans ((add_le_add (h₁ K K1 Ψ cΨ z hz s hs l hl B B0 fun l' h h' => hB l' (by omega)) (h₂ K K1 Ψ cΨ z hz s hs l hl B' B'0 hB')).trans ?_)
  have e1 : C₁ / √K ^ a ≤ (C₁ + C₂) / √K ^ a := by gcongr; linarith
  have e2 : C₂ / √K ^ (a + 1) ≤ (C₁ + C₂) / √K ^ (a + 1) := by gcongr; linarith
  have e3 : C₂ / √K ^ (n + 1) ≤ (C₁ + C₂) / √K ^ (n + 1) := by gcongr; linarith
  have := mul_le_mul_of_nonneg_right e1 B0
  have := mul_le_mul_of_nonneg_right e2 B'0
  have := mul_le_mul_of_nonneg_right e3 w0
  linarith

section
variable {L : Law ι W} {T : ℝ} {Z : Set P} {q p : P → ℝ → ι → ℝ} {M : P → ℝ → ι → ι → ℂ} {c : P → ℝ → ℂ} {A : P → ℝ → ℝ}

/-- A smooth quantity beyond its first orders at the history, seen through the packet times some distances, for all starts at once. -/
theorem part_here [CompleteSpace W] (fl : Flows L T Z q p M c A) {R : ℝ} (R0 : 0 < R) (m : ℕ) {a n : ℕ} (an : a ≤ n + 1) {G : Now ι × (ι → ℝ) → ℂ} (smooth : ContDiff ℝ (n + 1 : ℕ) G) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, a + m ≤ l'.length → l'.length ≤ n + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ‖thru K R (q z) (p z) (M z) (c z) (A z) Ψ s l (fun w => G w - given G (here (q z) (p z) (M z) s) a (away ι w.2))‖ ≤ C / √K ^ a * B + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  obtain ⟨C, C0, h⟩ := beside_part (scale W) m an smooth R0 fl.compact (e := fun z s => here (q z) (p z) (M z) s) (here_on fl) (away ι) (q := q) (p := p) (M := M) (c := c) (A := A) fl.held
  refine ⟨C, C0, fun K K1 Ψ cΨ z hz s hs l hl B B0 hB => ?_⟩
  have := h K K1 Ψ cΨ z hz s hs l hl B B0 hB
  simp only [scale_apply, here_away] at this
  exact this

/-- The same with two levels. -/
theorem part_here₂ [CompleteSpace W] (fl : Flows L T Z q p M c A) {R : ℝ} (R0 : 0 < R) (m : ℕ) {a n : ℕ} (an : a ≤ n) {G : Now ι × (ι → ℝ) → ℂ} (smooth : ContDiff ℝ (n + 1 : ℕ) G) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length = a + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ∀ B', 0 ≤ B' → (∀ l' : List ι, a + 1 + m ≤ l'.length → l'.length ≤ n + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B') →
      ‖thru K R (q z) (p z) (M z) (c z) (A z) Ψ s l (fun w => G w - given G (here (q z) (p z) (M z) s) a (away ι w.2))‖ ≤ C / √K ^ a * B + C / √K ^ (a + 1) * B' + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  obtain ⟨C, C0, h⟩ := beside_two (scale W) m an smooth R0 fl.compact (e := fun z s => here (q z) (p z) (M z) s) (here_on fl) (away ι) (q := q) (p := p) (M := M) (c := c) (A := A) fl.held
  refine ⟨C, C0, fun K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB' => ?_⟩
  have := h K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB'
  simp only [scale_apply, here_away] at this
  exact this

/-- A smooth function of the place, seen through the packet times some distances, for all starts at once. -/
theorem part_at [CompleteSpace W] (fl : Flows L T Z q p M c A) {R : ℝ} (R0 : 0 < R) (m : ℕ) {n : ℕ} {f : (ι → ℝ) → ℝ} (smooth : ContDiff ℝ (n + 1 : ℕ) f) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, m ≤ l'.length → l'.length ≤ n + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ‖thru K R (q z) (p z) (M z) (c z) (A z) Ψ s l (fun w => (f (w.1.1 + w.2) : ℂ))‖ ≤ C / √K ^ 0 * B + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  have sm : ContDiff ℝ (n + 1 : ℕ) fun x => (f x : ℂ) := Complex.ofRealCLM.contDiff.comp smooth
  obtain ⟨C, C0, h⟩ := beside_part (scale W) m (a := 0) (by omega) sm R0 fl.compact (e := q) fl.place (ContinuousLinearMap.id ℝ (ι → ℝ)) (q := q) (p := p) (M := M) (c := c) (A := A) fl.held
  refine ⟨C, C0, fun K K1 Ψ cΨ z hz s hs l hl B B0 hB => ?_⟩
  have := h K K1 Ψ cΨ z hz s hs l hl B B0 fun l' h h' => hB l' (by omega) h'
  simp only [scale_apply, given_zero, sub_zero, ContinuousLinearMap.id_apply] at this
  exact this

/-- The same with two levels. -/
theorem part_at₂ [CompleteSpace W] (fl : Flows L T Z q p M c A) {R : ℝ} (R0 : 0 < R) (m : ℕ) {n : ℕ} (n1 : 0 ≤ n) {f : (ι → ℝ) → ℝ} (smooth : ContDiff ℝ (n + 1 : ℕ) f) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length = m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ∀ B', 0 ≤ B' → (∀ l' : List ι, 1 + m ≤ l'.length → l'.length ≤ n + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B') →
      ‖thru K R (q z) (p z) (M z) (c z) (A z) Ψ s l (fun w => (f (w.1.1 + w.2) : ℂ))‖ ≤ C / √K ^ 0 * B + C / √K ^ 1 * B' + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  have sm : ContDiff ℝ (n + 1 : ℕ) fun x => (f x : ℂ) := Complex.ofRealCLM.contDiff.comp smooth
  obtain ⟨C, C0, h⟩ := beside_two (scale W) m (a := 0) n1 sm R0 fl.compact (e := q) fl.place (ContinuousLinearMap.id ℝ (ι → ℝ)) (q := q) (p := p) (M := M) (c := c) (A := A) fl.held
  refine ⟨C, C0, fun K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB' => ?_⟩
  have := h K K1 Ψ cΨ z hz s hs l hl B B0 (fun l' h => hB l' (by omega)) B' B'0 fun l' h h' => hB' l' (by omega) h'
  simp only [scale_apply, given_zero, sub_zero, ContinuousLinearMap.id_apply] at this
  exact this

/-- The energy of the content beyond its value on the history, for all starts at once. -/
theorem part_energy [CompleteSpace W] (fl : Flows L T Z q p M c A) {n : ℕ} (o : L.Smooth n) {R : ℝ} (R0 : 0 < R) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, 1 + m ≤ l'.length → l'.length ≤ n + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ‖∫ x, ((front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • (L.energy x (Ψ x) - L.energy (q z s) (Ψ x))‖ ≤ C / √K ^ 1 * B + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  obtain ⟨C, C0, h⟩ := beside_part (ContinuousLinearMap.id ℝ (W →L[ℂ] W)) m (a := 1) (n := n) (by omega) o.energy R0 fl.compact (e := q) fl.place (ContinuousLinearMap.id ℝ (ι → ℝ)) (q := q) (p := p) (M := M) (c := c) (A := A) fl.held
  refine ⟨C, C0, fun K K1 Ψ cΨ z hz s hs l hl B B0 hB => ?_⟩
  have := h K K1 Ψ cΨ z hz s hs l hl B B0 hB
  simp only [given_one, ContinuousLinearMap.id_apply, add_sub_cancel, ContinuousLinearMap.sub_apply] at this
  exact this

end
end

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Anytime Anyfront Anytrue Manystarts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {P : Type*} [TopologicalSpace P]

/-- What the slopes of the cut add to what the packet does not follow, for all starts at once. -/
noncomputable def hems (L : Law ι W) (R : ℝ) (q p : P → ℝ → ι → ℝ) (M : P → ℝ → ι → ι → ℂ) (y : ℝ × (P × ℝ) × (ι → ℝ)) : ℂ := hem L R (q y.2.1.1) (p y.2.1.1) (M y.2.1.1) (y.1, y.2.1.2, y.2.2)

/-- What the slope of the cut adds to the slope of a distance, for all starts at once. -/
noncomputable def lapz (L : Law ι W) (R : ℝ) (q : P → ℝ → ι → ℝ) (i : ι) (y : ℝ × (P × ℝ) × (ι → ℝ)) : ℂ := laps L R (q y.2.1.1) i (y.1, y.2.1.2, y.2.2)

section
variable {L : Law ι W} {T : ℝ} {Z : Set P} {q p : P → ℝ → ι → ℝ} {M : P → ℝ → ι → ι → ℂ} {c : P → ℝ → ℂ} {A : P → ℝ → ℝ}

attribute [local irreducible] brim in
theorem hems_cont {n : ℕ} (o : L.Smooth n) (fl : Flows L T Z q p M c A) (R : ℝ) : ContinuousOn (hems L R q p M) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := by
  have h₁ := cut₁_cont R
  have mm : MapsTo (fun y : ℝ × (P × ℝ) × (ι → ℝ) => y.2.1) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) (Z ×ˢ Icc 0 T) := fun y hy => hy.2.1
  have c21 : ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => y.2.1) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := by fun_prop
  have cq : ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => q y.2.1.1 y.2.1.2) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := fl.place.comp c21 mm
  have cp : ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => p y.2.1.1 y.2.1.2) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := fl.push.comp c21 mm
  have cM : ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => M y.2.1.1 y.2.1.2) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := fl.width.comp c21 mm
  have s' : ∀ i, ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => (speed L (p y.2.1.1 y.2.1.2) (q y.2.1.1 y.2.1.2) i : ℂ)) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := fun i =>
    Complex.continuous_ofReal.comp_continuousOn (((slopes_cont o).2.1 i).comp_continuousOn (cq.prodMk cp))
  have r : ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => 2 * (cut₁ R (far y.2.2) : ℂ)) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := by
    unfold far
    fun_prop
  have x : ∀ i, ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => (y.2.2 i : ℂ)) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := fun i => by fun_prop
  have all : ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => (y.1, q y.2.1.1 y.2.1.2, p y.2.1.1 y.2.1.2, bar (M y.2.1.1 y.2.1.2), y.2.2)) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) :=
    continuousOn_fst.prodMk (cq.prodMk (cp.prodMk ((bar_cont.comp_continuousOn cM).prodMk (by fun_prop))))
  exact ((r.mul (continuousOn_finset_sum _ fun i _ => (x i).mul (s' i))).neg).add (continuousOn_const.mul ((brim_joint o R).comp_continuousOn all))

theorem lapz_cont {n : ℕ} (o : L.Smooth n) (fl : Flows L T Z q p M c A) (R : ℝ) (i : ι) : ContinuousOn (lapz L R q i) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := by
  have h₁ := cut₁_cont R
  have mm : MapsTo (fun y : ℝ × (P × ℝ) × (ι → ℝ) => y.2.1) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) (Z ×ˢ Icc 0 T) := fun y hy => hy.2.1
  have c21 : ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => y.2.1) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := by fun_prop
  have a : ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => q y.2.1.1 y.2.1.2 + y.2.2) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := (fl.place.comp c21 mm).add (by fun_prop)
  have g : ∀ j, ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => (L.metric (q y.2.1.1 y.2.1.2 + y.2.2) i j : ℂ)) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := fun j => Complex.continuous_ofReal.comp_continuousOn ((o.metric i j).continuous.comp_continuousOn a)
  have x : ∀ j, ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => (y.2.2 j : ℂ)) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := fun j => by fun_prop
  have r : ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => 4 * (cut₁ R (far y.2.2) : ℂ)) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := by
    unfold far
    fun_prop
  unfold lapz laps lap
  exact r.mul (continuousOn_finset_sum _ fun j _ => (g j).mul (x j))

/-- What the slopes of the cut add, for all starts at once. -/
theorem part_hem (fl : Flows L T Z q p M c A) {n : ℕ} (o : L.Smooth n) {R : ℝ} (R0 : 0 < R) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m →
      ‖border K (q z) (p z) (M z) (c z) (A z) Ψ s l (hem L R (q z) (p z) (M z))‖ ≤ C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  obtain ⟨C, C0, h⟩ := beside_rim (W := W) m (n + 1) R0 fl.compact (hems_cont o fl R) (fun κ y x h => hem_zero L R _ _ _ κ y.2 (cut_near R0 h).2.1 (cut_near R0 h).2.2) (fun κ y x h => hem_zero L R _ _ _ κ y.2 (cut_far R0 h).2.1 (cut_far R0 h).2.2) (q := q) (p := p) (c := c) (A := A) fl.held
  exact ⟨C, C0, fun K K1 Ψ cΨ z hz s hs l hl => h K K1 Ψ cΨ z hz s hs l hl⟩

/-- What the slope of the cut adds to the slope of a distance, for all starts and all distances at once. -/
theorem part_lap (fl : Flows L T Z q p M c A) {n : ℕ} (o : L.Smooth n) {R : ℝ} (R0 : 0 < R) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i : ι, ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m →
      ‖border K (q z) (p z) (M z) (c z) (A z) Ψ s l (laps L R (q z) i)‖ ≤ C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  refine over (X := fun i C => ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m →
      ‖border K (q z) (p z) (M z) (c z) (A z) Ψ s l (laps L R (q z) i)‖ ≤ C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s) (fun i C C' le h K K1 Ψ cΨ z hz s hs l hl => (h K K1 Ψ cΨ z hz s hs l hl).trans ?_) fun i => ?_
  · have w0 := weight_nonneg K R (q z) (M z) (c z) Ψ s
    have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
    gcongr
  · obtain ⟨C, C0, h⟩ := beside_rim (W := W) m (n + 1) R0 fl.compact (lapz_cont o fl R i) (fun κ y x h => laps_zero L R _ i κ y.2 (cut_near R0 h).2.1) (fun κ y x h => laps_zero L R _ i κ y.2 (cut_far R0 h).2.1) (q := q) (p := p) (c := c) (A := A) fl.held
    exact ⟨C, C0, fun K K1 Ψ cΨ z hz s hs l hl => h K K1 Ψ cΨ z hz s hs l hl⟩

variable [CompleteSpace W]

/-- The slope of a distance beyond the speed of the history, for all starts and all distances at once. -/
theorem part_drift (fl : Flows L T Z q p M c A) {n : ℕ} (o : L.Smooth n) {R : ℝ} (R0 : 0 < R) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i : ι, ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length = 1 + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ∀ B', 0 ≤ B' → (∀ l' : List ι, 1 + 1 + m ≤ l'.length → l'.length ≤ n + 2 + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B') →
      ‖thru K R (q z) (p z) (M z) (c z) (A z) Ψ s l (fun w => drift L i w - (speed L (p z s) (q z s) i : ℂ))‖ ≤ C / √K ^ 1 * B + C / √K ^ (1 + 1) * B' + C / √K ^ (n + 2 + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  refine over (X := fun i C => ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length = 1 + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ∀ B', 0 ≤ B' → (∀ l' : List ι, 1 + 1 + m ≤ l'.length → l'.length ≤ n + 2 + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B') →
      ‖thru K R (q z) (p z) (M z) (c z) (A z) Ψ s l (fun w => drift L i w - (speed L (p z s) (q z s) i : ℂ))‖ ≤ C / √K ^ 1 * B + C / √K ^ (1 + 1) * B' + C / √K ^ (n + 2 + 1) * weight K R (q z) (M z) (c z) Ψ s)
    (fun i C C' le h K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB' => (h K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB').trans ?_) fun i => ?_
  · have w0 := weight_nonneg K R (q z) (M z) (c z) Ψ s
    have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
    gcongr
  · obtain ⟨C, C0, h⟩ := part_here₂ fl R0 m (a := 1) (n := n + 2) (by omega) (drift_smooth o i)
    refine ⟨C, C0, fun K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB' => ?_⟩
    have := h K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB'
    simp only [drift_one] at this
    exact this

/-- The terms with one slope, for all starts and all distances at once. -/
theorem part_first (fl : Flows L T Z q p M c A) {n : ℕ} (o : L.Smooth n) {R : ℝ} (R0 : 0 < R) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i : ι, ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, m ≤ l'.length → l'.length ≤ n + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ‖thru K R (q z) (p z) (M z) (c z) (A z) Ψ s l (fun w => (L.first (w.1.1 + w.2) i : ℂ))‖ ≤ C / √K ^ 0 * B + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  refine over (X := fun i C => ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, m ≤ l'.length → l'.length ≤ n + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ‖thru K R (q z) (p z) (M z) (c z) (A z) Ψ s l (fun w => (L.first (w.1.1 + w.2) i : ℂ))‖ ≤ C / √K ^ 0 * B + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s)
    (fun i C C' le h K K1 Ψ cΨ z hz s hs l hl B B0 hB => (h K K1 Ψ cΨ z hz s hs l hl B B0 hB).trans ?_) fun i => part_at fl R0 m (o.first i)
  have w0 := weight_nonneg K R (q z) (M z) (c z) Ψ s
  have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
  gcongr

/-- The metric, for all starts and all pairs of distances at once. -/
theorem part_metric (fl : Flows L T Z q p M c A) {n : ℕ} (o : L.Smooth n) {R : ℝ} (R0 : 0 < R) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ij : ι × ι, ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length = m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ∀ B', 0 ≤ B' → (∀ l' : List ι, 1 + m ≤ l'.length → l'.length ≤ n + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B') →
      ‖thru K R (q z) (p z) (M z) (c z) (A z) Ψ s l (fun w => (L.metric (w.1.1 + w.2) ij.1 ij.2 : ℂ))‖ ≤ C / √K ^ 0 * B + C / √K ^ 1 * B' + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  refine over (X := fun (ij : ι × ι) C => ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length = m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ∀ B', 0 ≤ B' → (∀ l' : List ι, 1 + m ≤ l'.length → l'.length ≤ n + m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B') →
      ‖thru K R (q z) (p z) (M z) (c z) (A z) Ψ s l (fun w => (L.metric (w.1.1 + w.2) ij.1 ij.2 : ℂ))‖ ≤ C / √K ^ 0 * B + C / √K ^ 1 * B' + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s)
    (fun ij C C' le h K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB' => (h K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB').trans ?_)
    fun (ij : ι × ι) => part_at₂ fl R0 m (Nat.zero_le n) ((o.metric ij.1 ij.2).of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 3)))
  have w0 := weight_nonneg K R (q z) (M z) (c z) Ψ s
  have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
  gcongr

end
end

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Anytime Anyfront Anytrue Manystarts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {P : Type*} [TopologicalSpace P]

theorem norm₁ {K : ℝ} (K0 : 0 < K) : ‖-(Complex.I * K / 2)‖ = K / 2 := by
  rw [norm_neg, norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg K0.le]; norm_num

theorem norm₂ : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num

theorem norm₃ {K : ℝ} (K0 : 0 < K) : ‖Complex.I * (K : ℂ)⁻¹ / 2‖ = K⁻¹ / 2 := by
  rw [norm_div, norm_mul, Complex.norm_I, norm_inv, Complex.norm_real, Real.norm_of_nonneg K0.le]; norm_num

theorem norm₄ : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
  rw [norm_div, Complex.norm_I]; norm_num

/-- A factor that is at most a power of `r` takes that many powers away. -/
theorem piece {r C Y t : ℝ} (r0 : 0 < r) (C0 : 0 ≤ C) (Y0 : 0 ≤ Y) {a i : ℕ} (h : t * r ^ i ≤ r ^ a) : t * (C / r ^ a * Y) ≤ C / r ^ i * Y := by
  have ha := pow_pos r0 a
  have hi := pow_pos r0 i
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ ha hi]
  nlinarith [mul_nonneg (mul_nonneg C0 Y0) (sub_nonneg.mpr h)]

/-- The three estimates for a neighbour with one distance less, together. -/
theorem less_real (K : ℝ) (K1 : 1 ≤ K) {C₆ C₇ C₈ B B' w x₁ x₂ x₃ : ℝ} (h₆ : 0 ≤ C₆) (h₇ : 0 ≤ C₇) (h₈ : 0 ≤ C₈) (B0 : 0 ≤ B) (B'0 : 0 ≤ B') (w0 : 0 ≤ w) (n : ℕ)
    (d₁ : x₁ ≤ C₆ / √K ^ 1 * B + C₆ / √K ^ (1 + 1) * B' + C₆ / √K ^ (n + 2 + 1) * w) (d₂ : x₂ ≤ C₇ / √K ^ 0 * B' + C₇ / √K ^ (n + 1) * w) (d₃ : x₃ ≤ C₈ / √K ^ (n + 1) * w) :
    √K * (x₁ + K⁻¹ / 2 * x₂ + K⁻¹ / 2 * x₃) ≤ (C₆ + C₇ + C₈) * B + (C₆ + C₇ + C₈) / √K * B' + (C₆ + C₇ + C₈) / √K ^ (n + 1) * w := by
  have K0 : 0 < K := by linarith
  have r1 : 1 ≤ √K := Real.one_le_sqrt.mpr K1
  have sq : K = √K ^ 2 := (Real.sq_sqrt K0.le).symm
  obtain ⟨r, hr⟩ : ∃ r, r = √K := ⟨_, rfl⟩
  rw [← hr] at r1 sq d₁ d₂ d₃ ⊢
  have r0 : 0 < r := by linarith
  subst sq
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = r * ((r ^ 2)⁻¹ / 2) := ⟨_, rfl⟩
  have t1 : τ * r = 1 / 2 := by rw [hτ]; field_simp
  have t0 : 0 ≤ τ := by rw [hτ]; positivity
  have tle : τ ≤ 1 := by nlinarith
  have rn := pow_pos r0 (n + 1)
  have p₁ : r * (C₆ / r ^ 1 * B) ≤ C₆ / r ^ 0 * B := piece r0 h₆ B0 (by simp)
  have p₂ : r * (C₆ / r ^ (1 + 1) * B') ≤ C₆ / r ^ 1 * B' := piece r0 h₆ B'0 (le_of_eq (by ring))
  have p₃ : r * (C₆ / r ^ (n + 2 + 1) * w) ≤ C₆ / r ^ (n + 1) * w := piece r0 h₆ w0 (by
    have : r ^ (n + 2 + 1) = r ^ (n + 1) * r ^ 2 := by ring
    rw [this]
    nlinarith [mul_nonneg rn.le (by nlinarith : 0 ≤ r ^ 2 - r)])
  have p₄ : τ * (C₇ / r ^ 0 * B') ≤ C₇ / r ^ 1 * B' := piece r0 h₇ B'0 (by rw [pow_one, pow_zero, t1]; norm_num)
  have p₅ : τ * (C₇ / r ^ (n + 1) * w) ≤ C₇ / r ^ (n + 1) * w := piece r0 h₇ w0 (mul_le_of_le_one_left rn.le tle)
  have p₆ : τ * (C₈ / r ^ (n + 1) * w) ≤ C₈ / r ^ (n + 1) * w := piece r0 h₈ w0 (mul_le_of_le_one_left rn.le tle)
  have s₁ := mul_le_mul_of_nonneg_left d₁ r0.le
  have s₂ := mul_le_mul_of_nonneg_left d₂ t0
  have s₃ := mul_le_mul_of_nonneg_left d₃ t0
  have e0 : r * (x₁ + (r ^ 2)⁻¹ / 2 * x₂ + (r ^ 2)⁻¹ / 2 * x₃) = r * x₁ + τ * x₂ + τ * x₃ := by rw [hτ]; ring
  have e : (C₆ + C₇ + C₈) * B + (C₆ + C₇ + C₈) / r * B' + (C₆ + C₇ + C₈) / r ^ (n + 1) * w
      = C₆ / r ^ 0 * B + C₆ / r ^ 1 * B' + C₆ / r ^ (n + 1) * w + C₇ / r ^ 1 * B' + C₇ / r ^ (n + 1) * w + C₈ / r ^ (n + 1) * w + (C₇ + C₈) * B + C₈ / r * B' := by ring
  have last := mul_nonneg (add_nonneg h₇ h₈) B0
  have last' : 0 ≤ C₈ / r * B' := by positivity
  rw [e0, e]
  rw [mul_add, mul_add] at s₁
  rw [mul_add] at s₂
  linarith

omit [Fintype ι] [DecidableEq ι] [InnerProductSpace ℂ W] [TopologicalSpace P] in
/-- A sum of `k` terms, each at most `b`. -/
theorem sum_fin_le {k : ℕ} {x : Fin k → W} {b : ℝ} (h : ∀ j, ‖x j‖ ≤ b) : ‖∑ j, x j‖ ≤ k * b := by
  calc _ ≤ ∑ j, ‖x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin k, b := Finset.sum_le_sum fun j _ => h j
    _ = k * b := by simp

omit [Fintype ι] [DecidableEq ι] [TopologicalSpace P] in
theorem seven (a b c d e f g : W) : ‖-(Complex.I • a) + (((((b + c) + d) + e) + f) + g)‖ ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖) + ‖f‖ + ‖g‖ := by
  have h₀ := norm_add_le (-(Complex.I • a)) (((((b + c) + d) + e) + f) + g)
  have h₁ := norm_add_le ((((b + c) + d) + e) + f) g
  have h₂ := norm_add_le (((b + c) + d) + e) f
  have h₃ := norm_add_le ((b + c) + d) e
  have h₄ := norm_add_le (b + c) d
  have h₅ := norm_add_le b c
  have h₆ : ‖-(Complex.I • a)‖ = ‖a‖ := by rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
  linarith

section
variable {L : Law ι W} {T : ℝ} {Z : Set P} {q p : P → ℝ → ι → ℝ} {M : P → ℝ → ι → ι → ℂ} {c : P → ℝ → ℂ} {A : P → ℝ → ℝ} [CompleteSpace W]

/-- The parts of the remainder with all distances: each has one more `1 / √K` than the neighbours that bound it. -/
theorem full_le (fl : Flows L T Z q p M c A) {n : ℕ} (o : L.Smooth n) {R : ℝ} (R0 : 0 < R) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B', 0 ≤ B' → (∀ l' : List ι, l'.length ≤ m + n + 2 → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B') →
      ‖∫ x, ((front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • (L.energy x (Ψ x) - L.energy (q z s) (Ψ x))‖
        + ‖(-(Complex.I * K / 2)) • thru K R (q z) (p z) (M z) (c z) (A z) Ψ s l (fun w => around L w - given (around L) (here (q z) (p z) (M z) s) 3 (away ι w.2))‖
        + ‖(1 / 2 : ℂ) • thru K R (q z) (p z) (M z) (c z) (A z) Ψ s l (fun w => beneath L w - given (beneath L) (here (q z) (p z) (M z) s) 1 (away ι w.2))‖
        + ‖(Complex.I * (K : ℂ)⁻¹ / 2) • thru K R (q z) (p z) (M z) (c z) (A z) Ψ s l (fun w => (L.tail (w.1.1 + w.2) : ℂ))‖
        + ‖border K (q z) (p z) (M z) (c z) (A z) Ψ s l (hem L R (q z) (p z) (M z))‖
        ≤ C / √K * B' + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  obtain ⟨C₁, C₁0, h₁⟩ := part_energy fl o R0 m
  obtain ⟨C₂, C₂0, h₂⟩ := part_here fl R0 m (a := 3) (n := n + 2) (by omega) (around_smooth o)
  obtain ⟨C₃, C₃0, h₃⟩ := part_here fl R0 m (a := 1) (n := n) (by omega) (beneath_smooth o)
  obtain ⟨C₄, C₄0, h₄⟩ := part_at fl R0 m o.tail
  obtain ⟨C₅, C₅0, h₅⟩ := part_hem fl o R0 m
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₅, by positivity, fun K K1 Ψ cΨ z hz s hs l hl B' B'0 hB' => ?_⟩
  have K0 : 0 < K := by linarith
  have w0 := weight_nonneg K R (q z) (M z) (c z) Ψ s
  have e₁ := h₁ K K1 Ψ cΨ z hz s hs l hl B' B'0 fun l' _ h' => hB' l' (by omega)
  have e₂ := h₂ K K1 Ψ cΨ z hz s hs l hl B' B'0 fun l' _ h' => hB' l' (by omega)
  have e₃ := h₃ K K1 Ψ cΨ z hz s hs l hl B' B'0 fun l' _ h' => hB' l' (by omega)
  have e₄ := h₄ K K1 Ψ cΨ z hz s hs l hl B' B'0 fun l' _ h' => hB' l' (by omega)
  have e₅ := h₅ K K1 Ψ cΨ z hz s hs l hl
  rw [norm_smul, norm_smul, norm_smul, norm₁ K0, norm₂, norm₃ K0]
  exact sums K K1 C₂0 C₃0 C₄0 C₅0 B'0 w0 n e₁ e₂ e₃ e₄ e₅

/-- The parts of the remainder with one distance less. They are not small against the neighbours with as many distances as the one that changes. -/
theorem less_le (fl : Flows L T Z q p M c A) {n : ℕ} (o : L.Smooth n) {R : ℝ} (R0 : 0 < R) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length ≤ m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ∀ B', 0 ≤ B' → (∀ l' : List ι, l'.length ≤ m + n + 2 → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B') →
      ‖(√K : ℂ) • ∑ j : Fin l.length, ((thru K R (q z) (p z) (M z) (c z) (A z) Ψ s (l.eraseIdx j) (fun w => drift L (l.get j) w - (speed L (p z s) (q z s) (l.get j) : ℂ))
          + (Complex.I * (K : ℂ)⁻¹ / 2) • thru K R (q z) (p z) (M z) (c z) (A z) Ψ s (l.eraseIdx j) (fun w => (L.first (w.1.1 + w.2) (l.get j) : ℂ)))
          + (Complex.I * (K : ℂ)⁻¹ / 2) • border K (q z) (p z) (M z) (c z) (A z) Ψ s (l.eraseIdx j) (laps L R (q z) (l.get j)))‖
        ≤ m * (C * B + C / √K * B' + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s) := by
  obtain ⟨C₆, C₆0, h₆⟩ := part_drift fl o R0 (m - 1)
  obtain ⟨C₇, C₇0, h₇⟩ := part_first fl o R0 (m - 1)
  obtain ⟨C₈, C₈0, h₈⟩ := part_lap fl o R0 (m - 1)
  refine ⟨C₆ + C₇ + C₈, by positivity, fun K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB' => ?_⟩
  have K0 : 0 < K := by linarith
  have w0 := weight_nonneg K R (q z) (M z) (c z) Ψ s
  rw [Finset.smul_sum]
  refine (sum_fin_le fun j => ?_).trans_eq (by rw [hl])
  have lj : (l.eraseIdx j).length = m - 1 := by rw [List.length_eraseIdx_of_lt j.2, hl]
  have m1 : 1 ≤ m := by have := j.2; omega
  have d₁ := h₆ (l.get j) K K1 Ψ cΨ z hz s hs (l.eraseIdx j) lj B B0 (fun l' h => hB l' (by omega)) B' B'0 (fun l' h h' => hB' l' (by omega))
  have d₂ := h₇ (l.get j) K K1 Ψ cΨ z hz s hs (l.eraseIdx j) lj B' B'0 (fun l' h h' => hB' l' (by omega))
  have d₃ := h₈ (l.get j) K K1 Ψ cΨ z hz s hs (l.eraseIdx j) lj
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg K)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) (Real.sqrt_nonneg K)).trans ?_
  rw [norm_smul, norm_smul, norm₃ K0]
  exact less_real K K1 C₆0 C₇0 C₈0 B0 B'0 w0 n d₁ d₂ d₃

/-- The parts of the remainder with two distances less. -/
theorem least_le (fl : Flows L T Z q p M c A) {n : ℕ} (o : L.Smooth n) {R : ℝ} (R0 : 0 < R) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length ≤ m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ∀ B', 0 ≤ B' → (∀ l' : List ι, l'.length ≤ m + n + 2 → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B') →
      ‖(Complex.I / 2 : ℂ) • ∑ j : Fin l.length, ∑ j' : Fin (l.eraseIdx j).length, thru K R (q z) (p z) (M z) (c z) (A z) Ψ s ((l.eraseIdx j).eraseIdx j') (fun w => (L.metric (w.1.1 + w.2) (l.get j) ((l.eraseIdx j).get j') : ℂ))‖
        ≤ m * (m * (C * B + C / √K * B' + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s)) := by
  obtain ⟨C₉, C₉0, h₉⟩ := part_metric fl o R0 (m - 2)
  refine ⟨C₉, C₉0, fun K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB' => ?_⟩
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  have w0 := weight_nonneg K R (q z) (M z) (c z) Ψ s
  have b0 : 0 ≤ C₉ * B + C₉ / √K * B' + C₉ / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by positivity
  rw [norm_smul, norm₄]
  have inner : ∀ j : Fin l.length, ‖∑ j' : Fin (l.eraseIdx j).length, thru K R (q z) (p z) (M z) (c z) (A z) Ψ s ((l.eraseIdx j).eraseIdx j') (fun w => (L.metric (w.1.1 + w.2) (l.get j) ((l.eraseIdx j).get j') : ℂ))‖
      ≤ m * (C₉ * B + C₉ / √K * B' + C₉ / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s) := fun j => by
    have lj : (l.eraseIdx j).length = m - 1 := by rw [List.length_eraseIdx_of_lt j.2, hl]
    refine (sum_fin_le fun j' => ?_).trans (mul_le_mul_of_nonneg_right (by rw [lj]; exact_mod_cast Nat.sub_le m 1) b0)
    have ljj : ((l.eraseIdx j).eraseIdx j').length = m - 2 := by rw [List.length_eraseIdx_of_lt j'.2, lj]; omega
    have := h₉ (l.get j, (l.eraseIdx j).get j') K K1 Ψ cΨ z hz s hs ((l.eraseIdx j).eraseIdx j') ljj B B0 (fun l' h => hB l' (by omega)) B' B'0 (fun l' h h' => hB' l' (by omega))
    rw [pow_zero, div_one, pow_one] at this
    exact this
  have outer := (sum_fin_le inner).trans_eq (by rw [hl])
  have n0 := norm_nonneg (∑ j : Fin l.length, ∑ j' : Fin (l.eraseIdx j).length, thru K R (q z) (p z) (M z) (c z) (A z) Ψ s ((l.eraseIdx j).eraseIdx j') (fun w => (L.metric (w.1.1 + w.2) (l.get j) ((l.eraseIdx j).get j') : ℂ)))
  linarith

end
end

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Anytime Anyfront Anytrue Manystarts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {P : Type*} [TopologicalSpace P]
variable {L : Law ι W} {T : ℝ} {Z : Set P} {q p : P → ℝ → ι → ℝ} {M : P → ℝ → ι → ι → ℂ} {c : P → ℝ → ℂ} {A : P → ℝ → ℝ} [CompleteSpace W]

/-- **The remainder of a neighbour with exactly `m` distances.** The neighbours with at most `m` distances come in with a number that does not fall with `K`, and with the number zero if `m = 0`. All others come in with `1 / √K`. -/
theorem rest_le (fl : Flows L T Z q p M c A) {n : ℕ} (o : L.Smooth n) {R : ℝ} (R0 : 0 < R) (m : ℕ) :
    ∃ Cb Cd, 0 ≤ Cb ∧ 0 ≤ Cd ∧ (m = 0 → Cb = 0) ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length ≤ m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ∀ B', 0 ≤ B' → (∀ l' : List ι, l'.length ≤ m + n + 2 → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B') →
      ‖-(Complex.I • ∫ x, ((front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • (L.energy x (Ψ x) - L.energy (q z s) (Ψ x))) + rests L K R (q z) (p z) (M z) (c z) (A z) Ψ s l‖
        ≤ Cb * B + Cd / √K * B' + Cd / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  obtain ⟨C₁, C₁0, h₁⟩ := full_le fl o R0 m
  obtain ⟨C₂, C₂0, h₂⟩ := less_le fl o R0 m
  obtain ⟨C₃, C₃0, h₃⟩ := least_le fl o R0 m
  refine ⟨m * C₂ + m * (m * C₃), C₁ + m * C₂ + m * (m * C₃), by positivity, by positivity, fun h => by subst h; simp, fun K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB' => ?_⟩
  have f := h₁ K K1 Ψ cΨ z hz s hs l hl B' B'0 hB'
  have g := h₂ K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB'
  have k := h₃ K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB'
  unfold rests
  refine (seven _ _ _ _ _ _ _).trans ?_
  have e : (m * C₂ + m * (m * C₃)) * B + (C₁ + m * C₂ + m * (m * C₃)) / √K * B' + (C₁ + m * C₂ + m * (m * C₃)) / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s
      = (C₁ / √K * B' + C₁ / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s) + m * (C₂ * B + C₂ / √K * B' + C₂ / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s)
        + m * (m * (C₃ * B + C₃ / √K * B' + C₃ / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s)) := by ring
  rw [e]
  exact add_le_add (add_le_add f g) k

/-- **The change of the neighbours, for many starts at once.** `fl` is a family of histories with their packets, one for each start `z` in a closed and bounded set. `Ψ` is a continuous state that obeys the equation near the history of `z`. Then each neighbour with at most `m` distances follows Schrödinger's equation with the energy that the content has on the history, up to a remainder `r`. The remainder is at most `C` times the neighbours with at most `m` distances (and nothing of this kind for the answer itself, `l = []`), plus `C / √K` times the neighbours with at most `m + n + 2` distances, plus a part that falls like `1 / √K ^ (n + 1)` for the weight of the state near the place. The number `C` is the same for all starts in `Z`, all moments and all `K ≥ 1`. -/
theorem neighbours_move (fl : Flows L T Z q p M c A) {n : ℕ} (o : L.Smooth n) {R : ℝ} (R0 : 0 < R) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, Obeys L K (tube T R (q z)) Ψ → ∀ l : List ι, l.length ≤ m → ∀ s ∈ Ioo 0 T,
      ∃ r : W, HasDerivAt (fun s => beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l) (-(Complex.I • L.energy (q z s) (beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l)) + r) s ∧
        ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length ≤ m → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) → ∀ B', 0 ≤ B' → (∀ l' : List ι, l'.length ≤ m + n + 2 → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B') →
          ‖r‖ ≤ (if l = [] then 0 else C * B) + C / √K * B' + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  obtain ⟨C, C0, h⟩ := upto (X := fun j C => ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = j → ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length ≤ j → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B) →
      ∀ B', 0 ≤ B' → (∀ l' : List ι, l'.length ≤ j + n + 2 → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B') →
      ‖-(Complex.I • ∫ x, ((front K l (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • (L.energy x (Ψ x) - L.energy (q z s) (Ψ x))) + rests L K R (q z) (p z) (M z) (c z) (A z) Ψ s l‖
        ≤ (if l = [] then 0 else C * B) + C / √K * B' + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s)
    (fun j C C' le h K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB' => (h K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB').trans (by
      have w0 := weight_nonneg K R (q z) (M z) (c z) Ψ s
      have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
      have a₁ : (if l = [] then 0 else C * B) ≤ (if l = [] then 0 else C' * B) := by
        split_ifs
        · exact le_rfl
        · exact mul_le_mul_of_nonneg_right le B0
      have a₂ : C / √K * B' ≤ C' / √K * B' := by gcongr
      have a₃ : C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s ≤ C' / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by gcongr
      linarith))
    (fun j => by
      obtain ⟨Cb, Cd, Cb0, Cd0, z0, h⟩ := rest_le fl o R0 j
      refine ⟨Cb + Cd, by positivity, fun K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB' => (h K K1 Ψ cΨ z hz s hs l hl B B0 hB B' B'0 hB').trans ?_⟩
      have w0 := weight_nonneg K R (q z) (M z) (c z) Ψ s
      have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
      have a₁ : Cb * B ≤ (if l = [] then 0 else (Cb + Cd) * B) := by
        split_ifs with hnil
        · have j0 : j = 0 := by rw [← hl, hnil, List.length_nil]
          rw [z0 j0, zero_mul]
        · nlinarith [mul_nonneg Cd0 B0]
      have a₂ : Cd / √K * B' ≤ (Cb + Cd) / √K * B' := by gcongr; linarith
      have a₃ : Cd / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s ≤ (Cb + Cd) / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by gcongr; linarith
      linarith) m
  refine ⟨C, C0, fun K K1 Ψ cΨ z hz so l hl s hs => ⟨(∫ x, wide' L K R (q z) (p z) (M z) (c z) (A z) l s x • Ψ x) + Complex.I • L.energy (q z s) (beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l), ?_, fun B B0 hB B' B'0 hB' => ?_⟩⟩
  · exact (beside_moves o R0 K (fl.moves z hz) (fl.goes z hz) l cΨ hs).congr_deriv (by abel)
  · rw [change o K1 R0 (fl.moves z hz) (fl.goes z hz) cΨ so (Ioo_subset_Icc_self hs) l]
    exact h l.length hl K K1 Ψ cΨ z hz s (Ioo_subset_Icc_self hs) l rfl B B0 (fun l' h' => hB l' (by omega)) B' B'0 (fun l' h' => hB' l' (by omega))

omit [CompleteSpace W] in
/-- Each neighbour is continuous in the moment, up to both ends. -/
theorem neighbours_cont (fl : Flows L T Z q p M c A) {n : ℕ} (o : L.Smooth n) {R : ℝ} (R0 : 0 < R) (K : ℝ) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) {z : P} (hz : z ∈ Z) (l : List ι) :
    ContinuousOn (fun s => beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l) (Icc 0 T) :=
  beside_cont o R0 K (fl.moves z hz) (fl.goes z hz) l cΨ
end

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Anytime Anyfront Anytrue Manystarts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {P : Type*} [TopologicalSpace P]

/-- What the slopes of the cut add to the packet, for all starts at once. -/
noncomputable def brimz (L : Law ι W) (R : ℝ) (q p : P → ℝ → ι → ℝ) (M : P → ℝ → ι → ι → ℂ) (y : ℝ × (P × ℝ) × (ι → ℝ)) : ℂ := brims L R (q y.2.1.1) (p y.2.1.1) (M y.2.1.1) (y.1, y.2.1.2, y.2.2)

omit [Fintype ι] [DecidableEq ι] [TopologicalSpace P] [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
/-- A sum over the letters of the empty list is zero. -/
theorem sum_nil {X : Type*} [AddCommMonoid X] (f : Fin ([] : List ι).length → X) : ∑ j, f j = 0 := Finset.sum_eq_zero fun j _ => Fin.elim0 j

variable {L : Law ι W} {T : ℝ} {Z : Set P} {q p : P → ℝ → ι → ℝ} {M : P → ℝ → ι → ι → ℂ} {c : P → ℝ → ℂ} {A : P → ℝ → ℝ}

attribute [local irreducible] brim in
theorem brimz_cont {n : ℕ} (o : L.Smooth n) (fl : Flows L T Z q p M c A) (R : ℝ) : ContinuousOn (brimz L R q p M) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := by
  have mm : MapsTo (fun y : ℝ × (P × ℝ) × (ι → ℝ) => y.2.1) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) (Z ×ˢ Icc 0 T) := fun y hy => hy.2.1
  have c21 : ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => y.2.1) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := by fun_prop
  have cq : ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => q y.2.1.1 y.2.1.2) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := fl.place.comp c21 mm
  have cp : ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => p y.2.1.1 y.2.1.2) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := fl.push.comp c21 mm
  have cM : ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => M y.2.1.1 y.2.1.2) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) := fl.width.comp c21 mm
  have all : ContinuousOn (fun y : ℝ × (P × ℝ) × (ι → ℝ) => (y.1, q y.2.1.1 y.2.1.2, p y.2.1.1 y.2.1.2, bar (M y.2.1.1 y.2.1.2), y.2.2)) (Icc 0 1 ×ˢ (Z ×ˢ Icc 0 T) ×ˢ univ) :=
    continuousOn_fst.prodMk (cq.prodMk (cp.prodMk ((bar_cont.comp_continuousOn cM).prodMk (by fun_prop))))
  exact (brim_joint o R).comp_continuousOn all

variable [CompleteSpace W]

/-- The five parts of the equation tested with the packet itself, each with one number for all starts. -/
theorem rule_parts (fl : Flows L T Z q p M c A) {n : ℕ} (o : L.Smooth n) {R : ℝ} (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, ∀ s ∈ Icc 0 T, ∀ B', 0 ≤ B' → (∀ l' : List ι, l'.length ≤ n + 2 → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B') →
      ‖thru K R (q z) (p z) (M z) (c z) (A z) Ψ s [] (fun w => around L w - ham L (p z s) (q z s))‖ ≤ C / √K * (B' + weight K R (q z) (M z) (c z) Ψ s / √K ^ n)
      ∧ ‖thru K R (q z) (p z) (M z) (c z) (A z) Ψ s [] (beneath L)‖ ≤ C * (B' + weight K R (q z) (M z) (c z) Ψ s / √K ^ n)
      ∧ ‖thru K R (q z) (p z) (M z) (c z) (A z) Ψ s [] (fun w => (L.tail (w.1.1 + w.2) : ℂ))‖ ≤ C * (B' + weight K R (q z) (M z) (c z) Ψ s / √K ^ n)
      ∧ ‖border K (q z) (p z) (M z) (c z) (A z) Ψ s [] (brims L R (q z) (p z) (M z))‖ ≤ C * (B' + weight K R (q z) (M z) (c z) Ψ s / √K ^ n)
      ∧ ‖∫ x, ((front K [] (x - q z s) : ℂ) * (starRingEnd ℂ) (packet K R (q z) (p z) (M z) (c z) (A z) s x)) • L.energy x (Ψ x)‖ ≤ C * (B' + weight K R (q z) (M z) (c z) Ψ s / √K ^ n) := by
  obtain ⟨C₁, C₁0, h₁⟩ := part_here fl R0 0 (a := 1) (n := n) (by omega) ((around_smooth o).of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 3)))
  obtain ⟨C₂, C₂0, h₂⟩ := part_here fl R0 0 (a := 0) (n := n) (by omega) (beneath_smooth o)
  obtain ⟨C₃, C₃0, h₃⟩ := part_at fl R0 0 o.tail
  obtain ⟨C₄, C₄0, h₄⟩ := beside_rim (W := W) 0 n R0 fl.compact (brimz_cont o fl R) (fun κ y x h => brims_zero L R _ _ _ κ y.2 (cut_near R0 h).2.1 (cut_near R0 h).2.2) (fun κ y x h => brims_zero L R _ _ _ κ y.2 (cut_far R0 h).2.1 (cut_far R0 h).2.2) (q := q) (p := p) (c := c) (A := A) fl.held
  obtain ⟨C₅, C₅0, h₅⟩ := beside_part (ContinuousLinearMap.id ℝ (W →L[ℂ] W)) 0 (a := 0) (n := n) (by omega) o.energy R0 fl.compact (e := q) fl.place (ContinuousLinearMap.id ℝ (ι → ℝ)) (q := q) (p := p) (M := M) (c := c) (A := A) fl.held
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₅, by positivity, fun K K1 Ψ cΨ z hz s hs B' B'0 hB' => ?_⟩
  have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
  have r1 : 1 ≤ √K := Real.one_le_sqrt.mpr K1
  have w0 := weight_nonneg K R (q z) (M z) (c z) Ψ s
  have F0 : 0 ≤ B' + weight K R (q z) (M z) (c z) Ψ s / √K ^ n := by positivity
  have d : weight K R (q z) (M z) (c z) Ψ s / √K ^ (n + 1) ≤ weight K R (q z) (M z) (c z) Ψ s / √K ^ n := div_le_div_of_nonneg_left w0 (by positivity) (pow_le_pow_right₀ r1 (by omega))
  have up : ∀ {C : ℝ}, 0 ≤ C → C ≤ C₁ + C₂ + C₃ + C₄ + C₅ → C / √K ^ 0 * B' + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s ≤ (C₁ + C₂ + C₃ + C₄ + C₅) * (B' + weight K R (q z) (M z) (c z) Ψ s / √K ^ n) := fun {C} C0 le => by
    rw [pow_zero, div_one, div_mul_eq_mul_div, mul_div_assoc]
    calc _ ≤ C * B' + C * (weight K R (q z) (M z) (c z) Ψ s / √K ^ n) := add_le_add le_rfl (mul_le_mul_of_nonneg_left d C0)
      _ = C * (B' + weight K R (q z) (M z) (c z) Ψ s / √K ^ n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right le F0
  have e₁ := h₁ K K1 Ψ cΨ z hz s hs [] rfl B' B'0 fun l' _ h' => hB' l' (by omega)
  have e₂ := h₂ K K1 Ψ cΨ z hz s hs [] rfl B' B'0 fun l' _ h' => hB' l' (by omega)
  have e₃ := h₃ K K1 Ψ cΨ z hz s hs [] rfl B' B'0 fun l' _ h' => hB' l' (by omega)
  have e₄ := h₄ K K1 Ψ cΨ z hz s hs [] rfl
  have e₅ := h₅ K K1 Ψ cΨ z hz s hs [] rfl B' B'0 fun l' _ h' => hB' l' (by omega)
  simp only [around_one] at e₁
  simp only [given_zero, sub_zero] at e₂
  simp only [given_zero, sub_zero, ContinuousLinearMap.id_apply, add_sub_cancel] at e₅
  refine ⟨e₁.trans ?_, e₂.trans (up C₂0 (by linarith)), e₃.trans (up C₃0 (by linarith)), e₄.trans ?_, e₅.trans (up C₅0 (by linarith))⟩
  · have : C₁ / √K ^ 1 * B' + C₁ / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s = C₁ / √K * (B' + weight K R (q z) (M z) (c z) Ψ s / √K ^ n) := by
      rw [pow_one, pow_succ]
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) rK.le) F0
  · calc _ = C₄ * (weight K R (q z) (M z) (c z) Ψ s / √K ^ n) := by rw [div_mul_eq_mul_div, mul_div_assoc]
      _ ≤ C₄ * (B' + weight K R (q z) (M z) (c z) Ψ s / √K ^ n) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left B'0) C₄0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) F0

/-- **Only the histories that the equation allows, for many starts at once.** Hamilton's function at the place and the momentum of the history, times the answer of the state, is at most `C / √K` times the neighbours with at most `n + 2` distances, plus a part that falls like `1 / √K ^ (n + 1)` for the weight of the state near the place. The number `C` is the same for all starts in `Z`, all moments and all `K ≥ 1`. -/
theorem rule_near (fl : Flows L T Z q p M c A) {n : ℕ} (o : L.Smooth n) {R : ℝ} (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ z ∈ Z, Obeys L K (tube T R (q z)) Ψ → ∀ s ∈ Icc 0 T, ∀ B', 0 ≤ B' → (∀ l' : List ι, l'.length ≤ n + 2 → ‖beside K R (q z) (p z) (M z) (c z) (A z) Ψ s l'‖ ≤ B') →
      |ham L (p z s) (q z s)| * ‖told K R (q z) (p z) (M z) (c z) (A z) Ψ s‖ ≤ C / √K * B' + C / √K ^ (n + 1) * weight K R (q z) (M z) (c z) Ψ s := by
  obtain ⟨C, C0, h⟩ := rule_parts fl o R0
  refine ⟨C + C + C + C + 2 * C + 0 + 0, by positivity, fun K K1 Ψ cΨ z hz so s hs B' B'0 hB' => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h K K1 Ψ cΨ z hz s hs B' B'0 hB'
  have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
  have e := told_front o K1 R0 (Anytrue.Look.of (fl.moves z hz) (fl.goes z hz)) (c z) (A z) cΨ so hs []
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← beside_nil]
  refine (gathered (D := 0) (G := 0) K1 e h₁ h₂ h₃ h₄ h₅ ?_ ?_).trans_eq ?_
  · rw [sum_nil, norm_zero, zero_mul, mul_zero]
  · rw [sum_nil, norm_zero, zero_mul]
  · rw [pow_succ]
    field_simp
end

#print axioms slopes_on
#print axioms beside_orders
#print axioms beside_rest
#print axioms beside_part
#print axioms beside_rim
#print axioms beside_le
#print axioms upto
#print axioms neighbours_le
#print axioms front₁_nil
#print axioms front₁_cons
#print axioms front_path
#print axioms looks_wide
#print axioms beside_moves
#print axioms beside_cont
#print axioms alg_one
#print axioms change_point
#print axioms parts_adds
#print axioms change
#print axioms over
#print axioms given_zero
#print axioms given_one
#print axioms drift_one
#print axioms here_on
#print axioms beside_two
#print axioms part_here
#print axioms part_here₂
#print axioms part_at
#print axioms part_at₂
#print axioms part_energy
#print axioms hems_cont
#print axioms lapz_cont
#print axioms part_hem
#print axioms part_lap
#print axioms part_drift
#print axioms part_first
#print axioms part_metric
#print axioms norm₁
#print axioms norm₂
#print axioms norm₃
#print axioms norm₄
#print axioms piece
#print axioms less_real
#print axioms sum_fin_le
#print axioms seven
#print axioms full_le
#print axioms less_le
#print axioms least_le
#print axioms rest_le
#print axioms neighbours_move
#print axioms neighbours_cont
#print axioms sum_nil
#print axioms brimz_cont
#print axioms rule_parts
#print axioms rule_near
end Allneighbours
