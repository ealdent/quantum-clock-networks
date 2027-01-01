import Manytones
import Anytrue
import Strongweak

/- **Where the weight of a state is.**

A state without time is asked about the starts of a grid: the places `spot K a₀ m` and the momenta `push K R k₀ n` (`Manytones`). `begun` is the answer at one start. `Manytones.nothing_missed` says that all places near a bounded set with all momenta together have at least a fixed part of the state there. This file shows which of these starts have little of it.

**What is proved.** In place of the cut of the packet there may stand any continuous function that is zero outside the ball. The squares of the answers through such windows, added up over any finite number of starts, are bounded by the whole of the state (`windows`). From this follow three results.

Large momenta (`fast_starts`, `fast_share`). Let the state have continuous slopes, and let the slopes, each with one factor `1 / K`, be together at most `P²` times the state. Then the starts with a momentum larger than `ρ` have at most the share `C (P² + 1 / K) / ρ²`. No equation is used.

Starts off the rule (`off_rule`, `off_share`). Let the state obey a law without time. Multiply the answer at each start by the value of Hamilton's function there, divided by `1 + |p|²`. The squares, added up over any finite number of starts, are at most `C / K` times the state. There is no bound on the momenta and no history.

Both together (`most_weight`). For finitely many laws that the state obeys, a fixed part of the state on a bounded set `Q` is at most what finitely many starts say, and an error. At these starts the momentum is at most `ρ` and each Hamilton's function is at most `δ`. The error is `C (P² + 1 / K) / ρ² + C (1 + ρ²)² / (δ² K)` times the state near `k`, a bounded set that contains the places of the grid near `Q`.

**What this does not show.** The bound `P` for the slopes is a hypothesis. It does not follow from the equation, because the metric on the heavy variables need not be positive. The error is measured by the state on all points within `R` of `k`, and the gain by the state on `Q`. If the state is much smaller on `Q` than near `k`, the result says little. The numbers depend on the laws, on `k`, on `R`, on the shape `M₀` of the packet and on the number of variables. The shape has to be symmetric. The slopes of the state are asked for on an open set that contains the balls, but the state itself is continuous everywhere. Nothing is said about later moments of a history. -/
namespace Wholeweight

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Historywave Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Manystarts Manytones

section
variable {α : Type*} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The root of the sum of the squares of the sizes of finitely many answers. -/
noncomputable def size (F : Finset α) (u : α → W) : ℝ := √(∑ z ∈ F, ‖u z‖ ^ 2)

omit [InnerProductSpace ℂ W] in
theorem size_nonneg (F : Finset α) (u : α → W) : 0 ≤ size F u := Real.sqrt_nonneg _

omit [InnerProductSpace ℂ W] in
theorem size_sq (F : Finset α) (u : α → W) : size F u ^ 2 = ∑ z ∈ F, ‖u z‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

omit [InnerProductSpace ℂ W] in
theorem size_mono {F : Finset α} {u v : α → W} (h : ∀ z ∈ F, ‖u z‖ ≤ ‖v z‖) : size F u ≤ size F v :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun z hz => pow_le_pow_left₀ (norm_nonneg _) (h z hz) 2)

omit [InnerProductSpace ℂ W] in
theorem size_congr {F : Finset α} {u v : α → W} (h : ∀ z ∈ F, u z = v z) : size F u = size F v := by
  rw [size, size, Finset.sum_congr rfl fun z hz => by rw [h z hz]]

omit [InnerProductSpace ℂ W] in
theorem size_add (F : Finset α) (u v : α → W) : size F (fun z => u z + v z) ≤ size F u + size F v := by
  have e : ∀ w : α → W, size F w = ‖(WithLp.toLp 2 fun z : F => w z : PiLp 2 fun _ : F => W)‖ := fun w => by
    rw [PiLp.norm_eq_of_L2, size, ← Finset.sum_coe_sort]
    rfl
  rw [e, e, e]
  exact norm_add_le (WithLp.toLp 2 fun z : F => u z : PiLp 2 fun _ : F => W) (WithLp.toLp 2 fun z : F => v z)

omit [InnerProductSpace ℂ W] in
theorem size_zero (F : Finset α) : size F (fun _ => (0 : W)) = 0 := by simp [size]

omit [InnerProductSpace ℂ W] in
theorem size_sum {σ : Type*} (S : Finset σ) (F : Finset α) (u : σ → α → W) : size F (fun z => ∑ s ∈ S, u s z) ≤ ∑ s ∈ S, size F (u s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [size_zero]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (size_add F _ _).trans (by linarith)

theorem size_smul (F : Finset α) (b : ℂ) (u : α → W) : size F (fun z => b • u z) = ‖b‖ * size F u := by
  rw [size, size, ← Real.sqrt_sq (norm_nonneg b), ← Real.sqrt_mul (by positivity), Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun z _ => by rw [norm_smul, mul_pow])
end

section
variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The packet at the start without its cut, at the distance `x` from its middle. -/
noncomputable def glow (K : ℝ) (M₀ : ι → ι → ℂ) (k x : ι → ℝ) : ℂ := Complex.exp (-(Complex.I * K * phase 0 k (bar M₀) x))

theorem glow_cont (K : ℝ) (M₀ : ι → ι → ℂ) (k : ι → ℝ) : Continuous (glow K M₀ k) := by unfold glow phase bend; fun_prop

theorem glow_size (K : ℝ) (M₀ : ι → ι → ℂ) (k x : ι → ℝ) : ‖glow K M₀ k x‖ ^ 2 = Real.exp (-(K * hold M₀ x)) := by
  rw [glow, exp_norm, show (bar M₀) = fun i j => (starRingEnd ℂ) (M₀ i j) from rfl, grip_hold, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Another momentum of the grid adds a wave. -/
theorem glow_push {K R : ℝ} (K0 : K ≠ 0) (R0 : R ≠ 0) (M₀ : ι → ι → ℂ) (a k₀ : ι → ℝ) (n : ι → ℤ) (q : ι → ℝ) :
    glow K M₀ (push K R k₀ n) (q - a) = Complex.exp ((Real.pi / (2 * R) * ∑ i, n i * a i : ℝ) * Complex.I) * (ripple R n q * glow K M₀ k₀ (q - a)) := by
  rw [glow, glow, ripple, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have s : ∑ i, (push K R k₀ n i : ℂ) * (q - a) i = ∑ i, (k₀ i : ℂ) * (q - a) i + Real.pi / (2 * R * K) * (∑ i, (n i : ℂ) * q i - ∑ i, (n i : ℂ) * a i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [push, Pi.sub_apply]
    push_cast
    ring
  have K0' : (K : ℂ) ≠ 0 := by exact_mod_cast K0
  have R0' : (R : ℂ) ≠ 0 := by exact_mod_cast R0
  rw [phase, phase, s]
  push_cast
  field_simp
  ring

/-- What the packet says at the start, with the cut written out. -/
theorem begun_glow (K R : ℝ) (M₀ : ι → ι → ℂ) (Ψ : (ι → ℝ) → W) (a k : ι → ℝ) : begun K R M₀ Ψ a k [] = ∫ q, (glow K M₀ k (q - a) * (cut R (far (q - a)) : ℂ)) • Ψ q := by
  rw [begun_lens]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  beta_reduce
  rw [lens, front_nil, Complex.ofReal_one, one_mul, wave, one_mul]
  rfl

/-- The packets at all places, with the squared distance to the power `j` in front, add up to at most `C / K ^ j`. -/
theorem places_far {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ (q a₀ : ι → ℝ) (F : Finset (ι → ℤ)) (j : ℕ), j ≤ 1 → ∑ m ∈ F, far (q - spot K a₀ m) ^ j * Real.exp (-(K * hold M₀ (q - spot K a₀ m))) ≤ C / K ^ j := by
  obtain ⟨C₀, C₀0, h₀⟩ := all_places pos 0
  obtain ⟨C₁, C₁0, h₁⟩ := all_places pos 1
  refine ⟨C₀ + Fintype.card ι * C₁, by positivity, fun K K1 q a₀ F j hj => ?_⟩
  have K0 : 0 < K := by linarith
  have t : 0 ≤ Fintype.card ι * C₁ := by positivity
  interval_cases j
  · have := h₀ K K1 q a₀ F [] rfl
    simp only [front_nil, one_pow, one_mul] at this
    simp only [pow_zero, one_mul, div_one]
    linarith
  · have e : ∀ x : ι → ℝ, far x = K⁻¹ * ∑ i, front K [i] x ^ 2 := fun x => by
      rw [far, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [front_cons, front_nil, mul_one, mul_pow, Real.sq_sqrt K0.le]
      field_simp
    calc _ = K⁻¹ * ∑ i, ∑ m ∈ F, front K [i] (q - spot K a₀ m) ^ 2 * Real.exp (-(K * hold M₀ (q - spot K a₀ m))) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [pow_one, ← Finset.sum_mul, e, mul_assoc]
      _ ≤ K⁻¹ * ∑ _i : ι, C₁ := by gcongr with i; exact h₁ K K1 q a₀ F [i] rfl
      _ = Fintype.card ι * C₁ / K ^ 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_one]; field_simp
      _ ≤ _ := by gcongr; linarith

/-- **The general bound.** In place of the cut there may stand any continuous function `H a` of the distance that is zero outside the ball and at most `h` times the power `j` of the distance. What all starts say through these windows, squared and added up, is at most `C h² / K ^ j` times the whole of the state. -/
theorem windows [CompleteSpace W] {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) {R : ℝ} (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Φ : (ι → ℝ) → W, ∀ (a₀ k₀ : ι → ℝ) (F : Finset ((ι → ℤ) × (ι → ℤ))) (B : Set (ι → ℝ)), MeasurableSet B → IntegrableOn (fun q => ‖Φ q‖ ^ 2) B →
      (∀ z ∈ F, {q | far (q - spot K a₀ z.1) ≤ R ^ 2} ⊆ B) → ∀ H : (ι → ℝ) → (ι → ℝ) → ℂ, (∀ z ∈ F, Continuous fun q => H (spot K a₀ z.1) (q - spot K a₀ z.1) • Φ q) → (∀ a x, R ^ 2 ≤ far x → H a x = 0) →
        ∀ h, 0 ≤ h → ∀ j ≤ 1, (∀ z ∈ F, ∀ x, far x ≤ R ^ 2 → ‖H (spot K a₀ z.1) x‖ ≤ h * √(far x) ^ j) →
          ∑ z ∈ F, ‖∫ q, (glow K M₀ (push K R k₀ z.2) (q - spot K a₀ z.1) * H (spot K a₀ z.1) (q - spot K a₀ z.1)) • Φ q‖ ^ 2 ≤ C * (h ^ 2 / K ^ j) * ∫ q in B, ‖Φ q‖ ^ 2 := by
  classical
  obtain ⟨C, C0, hC⟩ := places_far pos
  refine ⟨(4 * R) ^ Fintype.card ι * C, by positivity, fun K K1 Φ a₀ k₀ F B mB iB inside H cH out h h0 j j1 le => ?_⟩
  have K0 : 0 < K := by linarith
  obtain ⟨X, hX⟩ : ∃ X : (ι → ℤ) → (ι → ℝ) → W, X = fun m q => glow K M₀ k₀ (q - spot K a₀ m) • H (spot K a₀ m) (q - spot K a₀ m) • Φ q := ⟨_, rfl⟩
  have pair : F ⊆ F.image Prod.fst ×ˢ F.image Prod.snd := fun z hz => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
  have cX : ∀ m ∈ F.image Prod.fst, Continuous (X m) := fun m hm => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
    rw [hX]
    exact ((glow_cont K M₀ k₀).comp (by fun_prop)).smul (cH z hz)
  have zX : ∀ m q, R ^ 2 ≤ far (q - spot K a₀ m) → X m q = 0 := fun m q hq => by rw [hX]; beta_reduce; rw [out _ _ hq, zero_smul, smul_zero]
  have bX : ∀ m q, (∃ i, R < |q i - spot K a₀ m i|) → X m q = 0 := fun m q hq => zX m q (box_far R0 hq)
  have inB : ∀ m ∈ F.image Prod.fst, ∫ q, ‖X m q‖ ^ 2 = ∫ q in B, ‖X m q‖ ^ 2 := fun m hm => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_).symm
    rw [zX _ _ (le_of_not_ge fun h => hq (inside z hz h)), norm_zero, zero_pow two_ne_zero]
  have iX : ∀ m ∈ F.image Prod.fst, Integrable fun q => ‖X m q‖ ^ 2 := fun m hm => by
    have := cX m hm
    exact box_integrable (by fun_prop) fun q hq => by rw [bX m q hq, norm_zero, zero_pow two_ne_zero]
  have same : ∀ m n, ‖∫ q, (glow K M₀ (push K R k₀ n) (q - spot K a₀ m) * H (spot K a₀ m) (q - spot K a₀ m)) • Φ q‖ ^ 2 = ‖∫ q, ripple R n q • X m q‖ ^ 2 := fun m n => by
    have e : ∫ q, (glow K M₀ (push K R k₀ n) (q - spot K a₀ m) * H (spot K a₀ m) (q - spot K a₀ m)) • Φ q = Complex.exp ((Real.pi / (2 * R) * ∑ i, n i * spot K a₀ m i : ℝ) * Complex.I) • ∫ q, ripple R n q • X m q := by
      rw [← integral_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      beta_reduce
      rw [glow_push K0.ne' R0.ne', hX]
      simp only [mul_smul]
    rw [e, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have point : ∀ m ∈ F.image Prod.fst, ∀ q, ‖X m q‖ ^ 2 ≤ h ^ 2 * (far (q - spot K a₀ m) ^ j * Real.exp (-(K * hold M₀ (q - spot K a₀ m)))) * ‖Φ q‖ ^ 2 := fun m hm q => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
    have f0 := far_nonneg (q - spot K a₀ z.1)
    rcases le_total (far (q - spot K a₀ z.1)) (R ^ 2) with hq | hq
    · rw [hX]
      beta_reduce
      rw [norm_smul, norm_smul, mul_pow, mul_pow, glow_size]
      have b := pow_le_pow_left₀ (norm_nonneg _) (le z hz _ hq) 2
      have e : (h * √(far (q - spot K a₀ z.1)) ^ j) ^ 2 = h ^ 2 * far (q - spot K a₀ z.1) ^ j := by rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, Real.sq_sqrt f0]
      rw [e] at b
      calc _ ≤ Real.exp (-(K * hold M₀ (q - spot K a₀ z.1))) * (h ^ 2 * far (q - spot K a₀ z.1) ^ j * ‖Φ q‖ ^ 2) := by gcongr
        _ = _ := by ring
    · rw [zX _ _ hq, norm_zero, zero_pow two_ne_zero]
      positivity
  calc _ ≤ ∑ z ∈ F.image Prod.fst ×ˢ F.image Prod.snd, ‖∫ q, (glow K M₀ (push K R k₀ z.2) (q - spot K a₀ z.1) * H (spot K a₀ z.1) (q - spot K a₀ z.1)) • Φ q‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg pair fun _ _ _ => by positivity
    _ = ∑ m ∈ F.image Prod.fst, ∑ n ∈ F.image Prod.snd, ‖∫ q, ripple R n q • X m q‖ ^ 2 := by
        rw [Finset.sum_product]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => same m n
    _ ≤ ∑ m ∈ F.image Prod.fst, (4 * R) ^ Fintype.card ι * ∫ q in B, ‖X m q‖ ^ 2 := Finset.sum_le_sum fun m hm => by
        rw [← inB m hm]
        exact sum_le_hasSum _ (fun _ _ => by positivity) (all_tones R0 (cX m hm) (bX m))
    _ = (4 * R) ^ Fintype.card ι * ∫ q in B, ∑ m ∈ F.image Prod.fst, ‖X m q‖ ^ 2 := by
        rw [← Finset.mul_sum, integral_finset_sum _ fun m hm => (iX m hm).integrableOn]
    _ ≤ (4 * R) ^ Fintype.card ι * ∫ q in B, h ^ 2 * (C / K ^ j) * ‖Φ q‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (integral_mono (integrable_finset_sum _ fun m hm => (iX m hm).integrableOn) (iB.const_mul _) fun q => ?_) (by positivity)
        beta_reduce
        refine (Finset.sum_le_sum fun m hm => point m hm q).trans ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        gcongr
        exact hC K K1 q a₀ _ j j1
    _ = _ := by rw [integral_const_mul]; ring

/-- The general bound for the root of the sum. -/
theorem windows_size [CompleteSpace W] {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) {R : ℝ} (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Φ : (ι → ℝ) → W, ∀ (a₀ k₀ : ι → ℝ) (F : Finset ((ι → ℤ) × (ι → ℤ))) (B : Set (ι → ℝ)), MeasurableSet B → IntegrableOn (fun q => ‖Φ q‖ ^ 2) B →
      (∀ z ∈ F, {q | far (q - spot K a₀ z.1) ≤ R ^ 2} ⊆ B) → ∀ H : (ι → ℝ) → (ι → ℝ) → ℂ, (∀ z ∈ F, Continuous fun q => H (spot K a₀ z.1) (q - spot K a₀ z.1) • Φ q) → (∀ a x, R ^ 2 ≤ far x → H a x = 0) →
        ∀ h, 0 ≤ h → ∀ j ≤ 1, (∀ z ∈ F, ∀ x, far x ≤ R ^ 2 → ‖H (spot K a₀ z.1) x‖ ≤ h * √(far x) ^ j) →
          size F (fun z => ∫ q, (glow K M₀ (push K R k₀ z.2) (q - spot K a₀ z.1) * H (spot K a₀ z.1) (q - spot K a₀ z.1)) • Φ q) ≤ C * (h / √K ^ j) * √(∫ q in B, ‖Φ q‖ ^ 2) := by
  obtain ⟨C, C0, hC⟩ := windows (W := W) pos R0
  refine ⟨√C, Real.sqrt_nonneg _, fun K K1 Φ a₀ k₀ F B mB iB inside H cH out h h0 j j1 le => ?_⟩
  have K0 : 0 < K := by linarith
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (hC K K1 Φ a₀ k₀ F B mB iB inside H cH out h h0 j j1 le).trans_eq ?_⟩
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt C0, Real.sq_sqrt (integral_nonneg fun _ => by positivity), ← pow_mul, mul_comm j, pow_mul, Real.sq_sqrt K0.le]
end
end

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Historywave Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Manystarts Manytones Strongweak

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [DecidableEq ι] in
/-- The ball around a place, with the distance `far`, is closed and bounded. -/
theorem ball_compact (R : ℝ) (a : ι → ℝ) : IsCompact {q : ι → ℝ | far (q - a) ≤ R ^ 2} := by
  refine (isCompact_closedBall a |R|).of_isClosed_subset (isClosed_le (far_cont.comp (by fun_prop)) continuous_const) fun q hq => ?_
  by_contra h
  exact absurd (Everyhistory.ball_far R a h) (not_lt.mpr hq)

omit [DecidableEq ι] in
theorem cut_back (R : ℝ) (a : ι → ℝ) : Continuous fun q : ι → ℝ => (cut R (far (q - a)) : ℂ) := Complex.continuous_ofReal.comp ((cut_cont R).comp (far_cont.comp (by fun_prop)))

omit [DecidableEq ι] in
theorem cut₁_back (R : ℝ) (a : ι → ℝ) : Continuous fun q : ι → ℝ => (cut₁ R (far (q - a)) : ℂ) := Complex.continuous_ofReal.comp ((cut₁_cont R).comp (far_cont.comp (by fun_prop)))

omit [DecidableEq ι] in
/-- Four integrals with numbers in front are one. -/
theorem four {f₀ f₁ f₂ f₃ : (ι → ℝ) → W} (i₀ : Integrable f₀) (i₁ : Integrable f₁) (i₂ : Integrable f₂) (i₃ : Integrable f₃) (a b c : ℂ) :
    a • (∫ q, f₀ q) + b • (∫ q, f₁ q) + (∫ q, f₂ q) + c • (∫ q, f₃ q) = ∫ q, (a • f₀ q + b • f₁ q + f₂ q + c • f₃ q) := by
  have j₀ : Integrable fun q => a • f₀ q := i₀.smul a
  have j₁ : Integrable fun q => b • f₁ q := i₁.smul b
  have j₃ : Integrable fun q => c • f₃ q := i₃.smul c
  have k₁ : Integrable fun q => a • f₀ q + b • f₁ q := j₀.add j₁
  have k₂ : Integrable fun q => a • f₀ q + b • f₁ q + f₂ q := k₁.add i₂
  rw [integral_add k₂ j₃, integral_add k₁ i₂, integral_add j₀ j₁, integral_smul, integral_smul, integral_smul]

/-- **A momentum times the answer** is the answer for the slope of the state, and two parts that are small for large `K`. -/
theorem push_out [CompleteSpace W] {K : ℝ} (K0 : 0 < K) {R : ℝ} (R0 : 0 < R) {M₀ : ι → ι → ℂ} (even : ∀ i j, M₀ i j = M₀ j i) {U : Set (ι → ℝ)} (Uo : IsOpen U) {Ψ : (ι → ℝ) → W} {Ψ₁ : ι → (ι → ℝ) → W} (cΨ : Continuous Ψ)
    (cΨ₁ : ∀ i, ContinuousOn (Ψ₁ i) U) (slope : ∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) {a : ι → ℝ} (inside : {q | far (q - a) ≤ R ^ 2} ⊆ U) (p : ι → ℝ) (i : ι) :
    (p i : ℂ) • begun K R M₀ Ψ a p [] = (-Complex.I) • (∫ q, (glow K M₀ p (q - a) * (cut R (far (q - a)) : ℂ)) • ((K : ℂ)⁻¹ • Ψ₁ i q)) + ((-1 : ℂ) • (∫ q, (glow K M₀ p (q - a) * ((cut R (far (q - a)) : ℂ) * bend (bar M₀) (q - a) i)) • Ψ q)
      + (-(Complex.I * (K : ℂ)⁻¹)) • ∫ q, (glow K M₀ p (q - a) * ((cut₁ R (far (q - a)) : ℂ) * (2 * (q - a) i : ℝ))) • Ψ q) := by
  have K1 : (K : ℂ) ≠ 0 := by exact_mod_cast K0.ne'
  have ev : ∀ i j, bar M₀ i j = bar M₀ j i := fun i j => by rw [bar, bar, even]
  have S := ball_compact R a
  have out : ∀ q ∉ {q : ι → ℝ | far (q - a) ≤ R ^ 2}, cut R (far (q - a)) = 0 ∧ cut₁ R (far (q - a)) = 0 := fun q hq => by
    have := cut_far R0 (not_le.mp hq).le
    exact ⟨this.1, this.2.1⟩
  have cg : Continuous fun q : ι → ℝ => glow K M₀ p (q - a) := (glow_cont K M₀ p).comp (by fun_prop)
  have c0 := cut_back R a
  have c1 := cut₁_back R a
  have cb : Continuous fun q : ι → ℝ => bend (bar M₀) (q - a) i := by unfold bend; fun_prop
  have w : ∀ q, wave K R 1 0 p (bar M₀) (q - a) = glow K M₀ p (q - a) * (cut R (far (q - a)) : ℂ) := fun q => by rw [wave, one_mul, glow]
  have w₁ : ∀ q, wave₁ K R 1 0 p (bar M₀) i (q - a) = glow K M₀ p (q - a) * (-(Complex.I * K * (p i + bend (bar M₀) (q - a) i)) * (cut R (far (q - a)) : ℂ) + (cut₁ R (far (q - a)) : ℂ) * (2 * (q - a) i : ℝ)) := fun q => by
    rw [wave₁, one_mul, side, glow]
    push_cast
    ring
  have cw : Continuous fun q => wave K R 1 0 p (bar M₀) (q - a) := by simp only [w]; exact cg.mul c0
  have cw₁ : Continuous fun q => wave₁ K R 1 0 p (bar M₀) i (q - a) := by simp only [w₁]; fun_prop
  have P := parts Uo S inside cw.continuousOn cw₁.continuousOn cΨ.continuousOn (cΨ₁ i) (fun q hq => by rw [w, (out q hq).1]; simp) (fun q hq => by rw [w₁, (out q hq).1, (out q hq).2]; simp)
    (fun q _ => wave_side K R 1 (A := 0) (p := p) ev a i q) (slope i)
  have small : ∀ {g : (ι → ℝ) → ℂ}, Continuous g → (∀ q ∉ {q : ι → ℝ | far (q - a) ≤ R ^ 2}, g q = 0) → Integrable fun q => g q • Ψ q := fun cg z => (cg.smul cΨ).integrable_of_hasCompactSupport (HasCompactSupport.intro S fun q hq => by rw [z q hq, zero_smul])
  have i0 : Integrable fun q => (glow K M₀ p (q - a) * (cut R (far (q - a)) : ℂ)) • Ψ q := small (cg.mul c0) fun q hq => by rw [(out q hq).1]; simp
  have i2 : Integrable fun q => (glow K M₀ p (q - a) * ((cut R (far (q - a)) : ℂ) * bend (bar M₀) (q - a) i)) • Ψ q := small (cg.mul (c0.mul cb)) fun q hq => by rw [(out q hq).1]; simp
  have i3 : Integrable fun q => (glow K M₀ p (q - a) * ((cut₁ R (far (q - a)) : ℂ) * (2 * (q - a) i : ℝ))) • Ψ q := small (cg.mul (c1.mul (by fun_prop))) fun q hq => by rw [(out q hq).2]; simp
  have z1 : ∀ q ∉ {q : ι → ℝ | far (q - a) ≤ R ^ 2}, (glow K M₀ p (q - a) * (cut R (far (q - a)) : ℂ)) • ((K : ℂ)⁻¹ • Ψ₁ i q) = 0 := fun q hq => by rw [(out q hq).1]; simp
  have i1 : Integrable fun q => (glow K M₀ p (q - a) * (cut R (far (q - a)) : ℂ)) • ((K : ℂ)⁻¹ • Ψ₁ i q) :=
    (glue Uo S inside ((cg.mul c0).continuousOn.smul ((cΨ₁ i).const_smul (K : ℂ)⁻¹)) z1).integrable_of_hasCompactSupport (HasCompactSupport.intro S z1)
  rw [begun_glow, ← sub_eq_zero]
  have all : (Complex.I * (K : ℂ)⁻¹) • ∫ q, (wave₁ K R 1 0 p (bar M₀) i (q - a) • Ψ q + wave K R 1 0 p (bar M₀) (q - a) • Ψ₁ i q)
      = (p i : ℂ) • (∫ q, (glow K M₀ p (q - a) * (cut R (far (q - a)) : ℂ)) • Ψ q) + Complex.I • (∫ q, (glow K M₀ p (q - a) * (cut R (far (q - a)) : ℂ)) • ((K : ℂ)⁻¹ • Ψ₁ i q)) + (∫ q, (glow K M₀ p (q - a) * ((cut R (far (q - a)) : ℂ) * bend (bar M₀) (q - a) i)) • Ψ q)
        + (Complex.I * (K : ℂ)⁻¹) • ∫ q, (glow K M₀ p (q - a) * ((cut₁ R (far (q - a)) : ℂ) * (2 * (q - a) i : ℝ))) • Ψ q := by
    rw [four i0 i1 i2 i3, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    beta_reduce
    rw [w, w₁]
    have I2 := Complex.I_mul_I
    have e : Complex.I * (K : ℂ)⁻¹ * (glow K M₀ p (q - a) * (-(Complex.I * K * (p i + bend (bar M₀) (q - a) i)) * (cut R (far (q - a)) : ℂ) + (cut₁ R (far (q - a)) : ℂ) * (2 * (q - a) i : ℝ)))
        = (p i : ℂ) * (glow K M₀ p (q - a) * (cut R (far (q - a)) : ℂ)) + glow K M₀ p (q - a) * ((cut R (far (q - a)) : ℂ) * bend (bar M₀) (q - a) i) + Complex.I * (K : ℂ)⁻¹ * (glow K M₀ p (q - a) * ((cut₁ R (far (q - a)) : ℂ) * (2 * (q - a) i : ℝ))) := by
      have K2 : (K : ℂ)⁻¹ * K = 1 := inv_mul_cancel₀ K1
      linear_combination (-(glow K M₀ p (q - a)) * (p i + bend (bar M₀) (q - a) i) * (cut R (far (q - a)) : ℂ) * ((K : ℂ)⁻¹ * K)) * I2 + (glow K M₀ p (q - a) * (p i + bend (bar M₀) (q - a) i) * (cut R (far (q - a)) : ℂ)) * K2
    rw [smul_add, smul_smul, e]
    module
  rw [P, smul_zero] at all
  rw [all]
  module

/-- **The sum of the momenta.** For each direction, the momentum times the answer, squared and added up over all starts, is bounded by the slope of the state in this direction and by `1 / K` times the state. -/
theorem one_push [CompleteSpace W] {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (even : ∀ i j, M₀ i j = M₀ j i) {R : ℝ} (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ (U : Set (ι → ℝ)) (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W), IsOpen U → Continuous Ψ → (∀ i, ContinuousOn (Ψ₁ i) U) → (∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) →
      ∀ (a₀ k₀ : ι → ℝ) (F : Finset ((ι → ℤ) × (ι → ℤ))) (B : Set (ι → ℝ)), MeasurableSet B → B ⊆ U → IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B → (∀ i, IntegrableOn (fun q => ‖Ψ₁ i q‖ ^ 2) B) → (∀ z ∈ F, {q | far (q - spot K a₀ z.1) ≤ R ^ 2} ⊆ B) →
        ∀ i, size F (fun z => (push K R k₀ z.2 i : ℂ) • begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []) ≤ C * (√(∫ q in B, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) + √(∫ q in B, ‖Ψ q‖ ^ 2) / √K) := by
  obtain ⟨C, C0, hC⟩ := windows_size (W := W) pos R0
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ i, ∑ j, ‖bar M₀ i j‖ := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have lb : ∀ i j, ‖bar M₀ i j‖ ≤ b := fun i j => by
    rw [hb]
    exact (Finset.single_le_sum (f := fun j => ‖bar M₀ i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖bar M₀ i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  refine ⟨C * (1 + Fintype.card ι * b + 36 / R ^ 2), by positivity, fun K K1 U Ψ Ψ₁ Uo cΨ cΨ₁ slope a₀ k₀ F B mB BU iB iB₁ inside i => ?_⟩
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  have c1 : ∀ r, ‖(cut R r : ℂ)‖ ≤ 1 := fun r => by rw [Complex.norm_real]; exact (cut_le R r).1
  have iB' : IntegrableOn (fun q => ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) B := by
    simp only [norm_smul, mul_pow]
    exact (iB₁ i).const_mul _
  have h1 := hC K K1 (fun q => (K : ℂ)⁻¹ • Ψ₁ i q) a₀ k₀ F B mB iB' inside (fun _ x => (cut R (far x) : ℂ)) (fun z hz => by
      refine glue Uo (ball_compact R (spot K a₀ z.1)) ((inside z hz).trans BU) ((cut_back R (spot K a₀ z.1)).continuousOn.smul ((cΨ₁ i).const_smul (K : ℂ)⁻¹)) fun q hq => ?_
      beta_reduce
      rw [(cut_far R0 (not_le.mp hq).le).1]; simp) (fun a x hx => by beta_reduce; rw [(cut_far R0 hx).1, Complex.ofReal_zero]) 1 zero_le_one 0 zero_le_one fun z _ x _ => by rw [pow_zero, mul_one]; exact c1 _
  have h2 := hC K K1 Ψ a₀ k₀ F B mB iB inside (fun _ x => (cut R (far x) : ℂ) * bend (bar M₀) x i) (fun z _ => ((cut_back R (spot K a₀ z.1)).mul (by unfold bend; fun_prop)).smul cΨ) (fun a x hx => by beta_reduce; rw [(cut_far R0 hx).1]; simp) (Fintype.card ι * b) (by positivity) 1 le_rfl fun z _ x _ => by
      rw [pow_one, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (c1 _)).trans (bend_le lb x i)
  have h3 := hC K K1 Ψ a₀ k₀ F B mB iB inside (fun _ x => (cut₁ R (far x) : ℂ) * (2 * x i : ℝ)) (fun z _ => ((cut₁_back R (spot K a₀ z.1)).mul (by fun_prop)).smul cΨ) (fun a x hx => by beta_reduce; rw [(cut_far R0 hx).2.1]; simp) (36 / R ^ 2) (by positivity) 1 le_rfl fun z _ x _ => by
      rw [pow_one, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two]
      calc _ ≤ 18 / R ^ 2 * (2 * √(far x)) := by gcongr; exacts [(cut_le R _).2.1, one_le x i]
        _ = _ := by ring
  rw [pow_zero, div_one, mul_one] at h1
  rw [pow_one] at h2 h3
  rw [size_congr fun z hz => push_out K0 R0 even Uo cΨ cΨ₁ slope ((inside z hz).trans BU) (push K R k₀ z.2) i]
  refine (size_add F _ _).trans ((add_le_add le_rfl (size_add F _ _)).trans ?_)
  rw [size_smul, size_smul, size_smul, norm_neg, norm_neg, norm_neg, Complex.norm_I, norm_one, norm_mul, Complex.norm_I, norm_inv, Complex.norm_real, Real.norm_of_nonneg K0.le, one_mul, one_mul, one_mul]
  have i1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ K1
  have h3' := (mul_le_of_le_one_left (size_nonneg F _) i1).trans h3
  refine (add_le_add h1 (add_le_add h2 h3')).trans ?_
  obtain ⟨u, hu⟩ : ∃ u, u = √(∫ q in B, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = √(∫ q in B, ‖Ψ q‖ ^ 2) := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have v0 : 0 ≤ v := by rw [hv]; positivity
  rw [← hu, ← hv]
  have e : C * (1 + Fintype.card ι * b + 36 / R ^ 2) * (u + v / √K) = C * u + (C * (Fintype.card ι * b / √K) * v + C * (36 / R ^ 2 / √K) * v) + (C * (Fintype.card ι * b + 36 / R ^ 2) * u + C * (v / √K)) := by ring
  rw [e]
  exact le_add_of_nonneg_right (by positivity)

/-- **Large momenta.** Take any state with continuous slopes on an open set that contains `B`. The squares of the momenta times the squares of the answers, added up over finitely many starts of the grid whose balls lie in `B`, are at most a fixed number times the slopes of the state (each with one factor `1 / K`) and `1 / K` times the state. No equation is used. -/
theorem fast_starts [CompleteSpace W] {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (even : ∀ i j, M₀ i j = M₀ j i) {R : ℝ} (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ (U : Set (ι → ℝ)) (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W), IsOpen U → Continuous Ψ → (∀ i, ContinuousOn (Ψ₁ i) U) → (∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) →
      ∀ (a₀ k₀ : ι → ℝ) (F : Finset ((ι → ℤ) × (ι → ℤ))) (B : Set (ι → ℝ)), MeasurableSet B → B ⊆ U → IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B → (∀ i, IntegrableOn (fun q => ‖Ψ₁ i q‖ ^ 2) B) → (∀ z ∈ F, {q | far (q - spot K a₀ z.1) ≤ R ^ 2} ⊆ B) →
        ∑ z ∈ F, (∑ i, push K R k₀ z.2 i ^ 2) * ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 ≤ C * ((∑ i, ∫ q in B, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) + K⁻¹ * ∫ q in B, ‖Ψ q‖ ^ 2) := by
  obtain ⟨C, C0, hC⟩ := one_push (W := W) pos even R0
  refine ⟨2 * C ^ 2 * (1 + Fintype.card ι), by positivity, fun K K1 U Ψ Ψ₁ Uo cΨ cΨ₁ slope a₀ k₀ F B mB BU iB iB₁ inside => ?_⟩
  have K0 : 0 < K := by linarith
  have J0 : ∀ i, 0 ≤ ∫ q in B, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 := fun i => integral_nonneg fun _ => by positivity
  have I0 : 0 ≤ ∫ q in B, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  have each : ∀ i, ∑ z ∈ F, push K R k₀ z.2 i ^ 2 * ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 ≤ 2 * C ^ 2 * (∫ q in B, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) + 2 * C ^ 2 * (K⁻¹ * ∫ q in B, ‖Ψ q‖ ^ 2) := fun i => by
    have h := pow_le_pow_left₀ (size_nonneg F _) (hC K K1 U Ψ Ψ₁ Uo cΨ cΨ₁ slope a₀ k₀ F B mB BU iB iB₁ inside i) 2
    rw [size_sq] at h
    simp only [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    refine h.trans ((mul_le_mul_of_nonneg_left add_sq_le (by positivity)).trans_eq ?_)
    simp only [norm_smul, mul_pow] at J0 ⊢
    rw [Real.sq_sqrt (J0 i), div_pow, Real.sq_sqrt I0, Real.sq_sqrt K0.le]
    ring
  calc _ = ∑ i, ∑ z ∈ F, push K R k₀ z.2 i ^ 2 * ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_mul _ _ _
    _ ≤ ∑ i, (2 * C ^ 2 * (∫ q in B, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) + 2 * C ^ 2 * (K⁻¹ * ∫ q in B, ‖Ψ q‖ ^ 2)) := Finset.sum_le_sum fun i _ => each i
    _ = 2 * C ^ 2 * (∑ i, ∫ q in B, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) + 2 * C ^ 2 * Fintype.card ι * (K⁻¹ * ∫ q in B, ‖Ψ q‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := by
        have S0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => J0 i
        have V0 : 0 ≤ K⁻¹ * ∫ q in B, ‖Ψ q‖ ^ 2 := by positivity
        have t1 : 0 ≤ 2 * C ^ 2 * Fintype.card ι * (∑ i, ∫ q in B, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) := by positivity
        have t2 : 0 ≤ 2 * C ^ 2 * (K⁻¹ * ∫ q in B, ‖Ψ q‖ ^ 2) := by positivity
        linear_combination t1 + t2

/-- **The share of the large momenta.** If the slopes of the state, each with one factor `1 / K`, are together at most `P²` times the state, then the starts with a momentum larger than `ρ` carry at most the share `C (P² + 1 / K) / ρ²` of the state. -/
theorem fast_share [CompleteSpace W] {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (even : ∀ i j, M₀ i j = M₀ j i) {R : ℝ} (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ (U : Set (ι → ℝ)) (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W), IsOpen U → Continuous Ψ → (∀ i, ContinuousOn (Ψ₁ i) U) → (∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) →
      ∀ (a₀ k₀ : ι → ℝ) (F : Finset ((ι → ℤ) × (ι → ℤ))) (B : Set (ι → ℝ)), MeasurableSet B → B ⊆ U → IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B → (∀ i, IntegrableOn (fun q => ‖Ψ₁ i q‖ ^ 2) B) → (∀ z ∈ F, {q | far (q - spot K a₀ z.1) ≤ R ^ 2} ⊆ B) →
        ∀ P ρ : ℝ, 0 < ρ → ∑ i, ∫ q in B, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in B, ‖Ψ q‖ ^ 2 → (∀ z ∈ F, ρ ^ 2 < ∑ i, push K R k₀ z.2 i ^ 2) →
          ∑ z ∈ F, ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 ≤ C * (P ^ 2 + 1 / K) / ρ ^ 2 * ∫ q in B, ‖Ψ q‖ ^ 2 := by
  obtain ⟨C, C0, hC⟩ := fast_starts (W := W) pos even R0
  refine ⟨C, C0, fun K K1 U Ψ Ψ₁ Uo cΨ cΨ₁ slope a₀ k₀ F B mB BU iB iB₁ inside P ρ ρ0 hP fast => ?_⟩
  have h := hC K K1 U Ψ Ψ₁ Uo cΨ cΨ₁ slope a₀ k₀ F B mB BU iB iB₁ inside
  have low : ρ ^ 2 * ∑ z ∈ F, ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 ≤ C * (P ^ 2 + 1 / K) * ∫ q in B, ‖Ψ q‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (fast z hz).le (sq_nonneg _)).trans (h.trans ?_)
    rw [mul_assoc C, add_mul, one_div]
    gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact low
end

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Anytime Manystarts Manytones

section
variable {ι : Type*} [Fintype ι]

/-- `f a x` is at most a number times the distance `x`, for all places `a` in `k` and all `x` in the ball. -/
def Small (k : Set (ι → ℝ)) (R : ℝ) (f : (ι → ℝ) → (ι → ℝ) → ℂ) : Prop := ∃ h, 0 ≤ h ∧ ∀ a ∈ k, ∀ x, far x ≤ R ^ 2 → ‖f a x‖ ≤ h * √(far x)

/-- `f a x` is bounded for all places `a` in `k` and all `x` in the ball. -/
def Bounded (k : Set (ι → ℝ)) (R : ℝ) (f : (ι → ℝ) → (ι → ℝ) → ℂ) : Prop := ∃ h, 0 ≤ h ∧ ∀ a ∈ k, ∀ x, far x ≤ R ^ 2 → ‖f a x‖ ≤ h

variable {k : Set (ι → ℝ)} {R : ℝ} {f g : (ι → ℝ) → (ι → ℝ) → ℂ}

theorem in_ball {x : ι → ℝ} (hx : far x ≤ R ^ 2) : x ∈ Metric.closedBall (0 : ι → ℝ) |R| := by
  rw [mem_closedBall_zero_iff]
  exact (norm_le_far _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hx)

theorem bounded_of (kc : IsCompact k) (c : Continuous fun z : (ι → ℝ) × (ι → ℝ) => f z.1 z.2) : Bounded k R f := by
  obtain ⟨h, hh⟩ := (kc.prod (isCompact_closedBall (0 : ι → ℝ) |R|)).exists_bound_of_continuousOn c.continuousOn
  exact ⟨|h|, abs_nonneg h, fun a ha x hx => (hh (a, x) ⟨ha, in_ball hx⟩).trans (le_abs_self h)⟩

theorem Small.add (hf : Small k R f) (hg : Small k R g) : Small k R fun a x => f a x + g a x := by
  obtain ⟨h, h0, hh⟩ := hf
  obtain ⟨h', h0', hh'⟩ := hg
  exact ⟨h + h', by positivity, fun a ha x hx => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hh a ha x hx) (hh' a ha x hx))⟩

theorem Small.sum {σ : Type*} [Fintype σ] {f : σ → (ι → ℝ) → (ι → ℝ) → ℂ} (hf : ∀ s, Small k R (f s)) : Small k R fun a x => ∑ s, f s a x := by
  choose h h0 hh using hf
  exact ⟨∑ s, h s, Finset.sum_nonneg fun s _ => h0 s, fun a ha x hx => (norm_sum_le _ _).trans (by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun s _ => hh s a ha x hx)⟩

theorem Small.mul (hg : Bounded k R g) (hf : Small k R f) : Small k R fun a x => g a x * f a x := by
  obtain ⟨h, h0, hh⟩ := hf
  obtain ⟨h', h0', hh'⟩ := hg
  exact ⟨h' * h, by positivity, fun a ha x hx => by rw [norm_mul, mul_assoc]; exact mul_le_mul (hh' a ha x hx) (hh a ha x hx) (norm_nonneg _) h0'⟩

theorem small_bend (N : ι → ι → ℂ) (i : ι) : Small k R fun _ x => bend N x i := by
  have : ∀ j, Small k R fun _ x => N i j * x j := fun j => ⟨‖N i j‖, norm_nonneg _, fun a _ x _ => by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (one_le x j) (norm_nonneg _)⟩
  exact Small.sum this

/-- A smooth coefficient changes at most by a number times the distance. -/
theorem small_step (kc : IsCompact k) (R : ℝ) {c : (ι → ℝ) → ℝ} (sc : ContDiff ℝ 1 c) : Small k R fun a x => (c (a + x) : ℂ) - c a := by
  have tube' : IsCompact ((fun z : (ι → ℝ) × (ι → ℝ) => z.1 + z.2) '' (k ×ˢ Metric.closedBall (0 : ι → ℝ) |R|)) := (kc.prod (isCompact_closedBall _ _)).image (by fun_prop)
  obtain ⟨L, L0, hL⟩ := orders_near (m := 0) (by exact_mod_cast sc) tube'
  refine ⟨L, L0, fun a ha x hx => ?_⟩
  have := hL a x fun t ht => ⟨(a, t • x), ⟨ha, ?_⟩, rfl⟩
  · rw [given, zero_add, Finset.sum_range_one, iteratedFDeriv_zero_apply, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, pow_one] at this
    beta_reduce
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact this.trans (mul_le_mul_of_nonneg_left (norm_le_far x) L0)
  · have h := in_ball hx
    rw [mem_closedBall_zero_iff] at h ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h

end

section
variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **Windows that are polynomials in the momentum.** If each power of the momentum is at most `1 + |p|²`, then the answers through such windows, divided by `1 + |p|²`, have the general bound, with no bound on the momenta. -/
theorem poly [CompleteSpace W] {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) {R : ℝ} (R0 : 0 < R) {σ : Type*} [Fintype σ] {P : σ → (ι → ℝ) → ℝ} (hP : ∀ s p, |P s p| ≤ 1 + far p) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Φ : (ι → ℝ) → W, Continuous Φ → ∀ (a₀ k₀ : ι → ℝ) (F : Finset ((ι → ℤ) × (ι → ℤ))) (B : Set (ι → ℝ)), MeasurableSet B → IntegrableOn (fun q => ‖Φ q‖ ^ 2) B →
      (∀ z ∈ F, {q | far (q - spot K a₀ z.1) ≤ R ^ 2} ⊆ B) → ∀ H : σ → (ι → ℝ) → (ι → ℝ) → ℂ, (∀ s a, Continuous (H s a)) → (∀ s a x, R ^ 2 ≤ far x → H s a x = 0) →
        ∀ h, 0 ≤ h → ∀ j ≤ 1, (∀ s, ∀ z ∈ F, ∀ x, far x ≤ R ^ 2 → ‖H s (spot K a₀ z.1) x‖ ≤ h * √(far x) ^ j) →
          size F (fun z => ((1 + far (push K R k₀ z.2) : ℝ) : ℂ)⁻¹ • ∫ q, (glow K M₀ (push K R k₀ z.2) (q - spot K a₀ z.1) * ∑ s, (P s (push K R k₀ z.2) : ℂ) * H s (spot K a₀ z.1) (q - spot K a₀ z.1)) • Φ q) ≤ C * (h / √K ^ j) * √(∫ q in B, ‖Φ q‖ ^ 2) := by
  obtain ⟨C, C0, hC⟩ := windows_size (W := W) pos R0
  refine ⟨Fintype.card σ * C, by positivity, fun K K1 Φ cΦ a₀ k₀ F B mB iB inside H cH out h h0 j j1 le => ?_⟩
  have b := fun s => hC K K1 Φ a₀ k₀ F B mB iB inside (H s) (fun z _ => ((cH s _).comp (by fun_prop)).smul cΦ) (out s) h h0 j j1 (le s)
  have i : ∀ s (z : (ι → ℤ) × (ι → ℤ)), Integrable fun q => (glow K M₀ (push K R k₀ z.2) (q - spot K a₀ z.1) * H s (spot K a₀ z.1) (q - spot K a₀ z.1)) • Φ q := fun s z => by
    refine box_integrable (δ := R) (a := spot K a₀ z.1) ((((glow_cont K M₀ _).comp (by fun_prop)).mul ((cH s _).comp (by fun_prop))).smul cΦ) fun q hq => ?_
    rw [out s _ _ (box_far R0 (x := q - spot K a₀ z.1) hq), mul_zero, zero_smul]
  have e : ∀ z ∈ F, ((1 + far (push K R k₀ z.2) : ℝ) : ℂ)⁻¹ • ∫ q, (glow K M₀ (push K R k₀ z.2) (q - spot K a₀ z.1) * ∑ s, (P s (push K R k₀ z.2) : ℂ) * H s (spot K a₀ z.1) (q - spot K a₀ z.1)) • Φ q
      = ∑ s, (((1 + far (push K R k₀ z.2) : ℝ) : ℂ)⁻¹ * P s (push K R k₀ z.2)) • ∫ q, (glow K M₀ (push K R k₀ z.2) (q - spot K a₀ z.1) * H s (spot K a₀ z.1) (q - spot K a₀ z.1)) • Φ q := fun z _ => by
    have g : ∫ q, (glow K M₀ (push K R k₀ z.2) (q - spot K a₀ z.1) * ∑ s, (P s (push K R k₀ z.2) : ℂ) * H s (spot K a₀ z.1) (q - spot K a₀ z.1)) • Φ q
        = ∫ q, ∑ s, (P s (push K R k₀ z.2) : ℂ) • (glow K M₀ (push K R k₀ z.2) (q - spot K a₀ z.1) * H s (spot K a₀ z.1) (q - spot K a₀ z.1)) • Φ q := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      beta_reduce
      rw [Finset.mul_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun s _ => by rw [smul_smul]; congr 1; ring
    have i' : ∀ s, Integrable fun q => (P s (push K R k₀ z.2) : ℂ) • (glow K M₀ (push K R k₀ z.2) (q - spot K a₀ z.1) * H s (spot K a₀ z.1) (q - spot K a₀ z.1)) • Φ q := fun s => (i s z).smul (P s (push K R k₀ z.2) : ℂ)
    rw [g, integral_finset_sum _ fun s _ => i' s, Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [integral_smul, smul_smul]
  rw [size_congr e]
  refine (size_sum _ F _).trans ((Finset.sum_le_sum fun s _ => (size_mono fun z _ => ?_).trans (b s)).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring))
  have f0 := far_nonneg (push K R k₀ z.2)
  rw [norm_smul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [inv_mul_le_one₀ (by positivity)]
  exact hP s _

/-- The powers of the momentum in Hamilton's function: two, one and none. -/
noncomputable def power : (ι × ι) ⊕ (ι ⊕ Unit) → (ι → ℝ) → ℝ := Sum.elim (fun s p => p s.1 * p s.2) (Sum.elim (fun i p => p i) fun _ _ => 1)

theorem power_le (s : (ι × ι) ⊕ (ι ⊕ Unit)) (p : ι → ℝ) : |power s p| ≤ 1 + far p := by
  have f0 := far_nonneg p
  have sq := Real.sq_sqrt f0
  have r0 := Real.sqrt_nonneg (far p)
  rcases s with s | i | _
  · simp only [power, Sum.elim_inl, abs_mul]
    have := mul_le_mul (one_le p s.1) (one_le p s.2) (abs_nonneg _) r0
    nlinarith
  · simp only [power, Sum.elim_inl, Sum.elim_inr]
    have := one_le p i
    nlinarith [sq_nonneg (√(far p) - 1)]
  · simp only [power, Sum.elim_inr, abs_one]
    linarith

/-- What stands at each power of the momentum if Hamilton's function at the middle is taken away. -/
noncomputable def change (L : Law ι W) (N : ι → ι → ℂ) : (ι × ι) ⊕ (ι ⊕ Unit) → (ι → ℝ) → (ι → ℝ) → ℂ :=
  Sum.elim (fun s a x => (L.metric (a + x) s.1 s.2 : ℂ) - L.metric a s.1 s.2)
    (Sum.elim (fun i a x => ∑ j, (2 * (L.metric (a + x) i j : ℂ)) * bend N x j + 2 * ((L.shift (a + x) i : ℂ) - L.shift a i))
      fun _ a x => ∑ i, ∑ j, ((L.metric (a + x) i j : ℂ) * bend N x i) * bend N x j + ∑ i, (2 * (L.shift (a + x) i : ℂ)) * bend N x i + ((L.V (a + x) : ℂ) - L.V a))

omit [InnerProductSpace ℂ W] in
theorem three_sums (f : (ι × ι) ⊕ (ι ⊕ Unit) → ℂ) : ∑ s, f s = ∑ i, ∑ j, f (Sum.inl (i, j)) + (∑ i, f (Sum.inr (Sum.inl i)) + f (Sum.inr (Sum.inr ()))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp

/-- **Hamilton's function beyond its value at the middle**, sorted by the powers of the momentum. -/
theorem change_is {L : Law ι W} (even : ∀ q i j, L.metric q i j = L.metric q j i) (N : ι → ι → ℂ) (p a x : ι → ℝ) :
    symbol L (a + x) (pace p N x) - ham L p a = ∑ s, (power s p : ℂ) * change L N s a x := by
  rw [three_sums]
  simp only [power, change, Sum.elim_inl, Sum.elim_inr, symbol, ham, pace]
  push_cast
  have e : ∑ i, ∑ j, (L.metric (a + x) i j : ℂ) * (p i + bend N x i) * (p j + bend N x j) = ∑ i, ∑ j, (L.metric (a + x) i j : ℂ) * p i * p j + ∑ i, (p i : ℂ) * ∑ j, 2 * (L.metric (a + x) i j : ℂ) * bend N x j + ∑ i, ∑ j, (L.metric (a + x) i j : ℂ) * bend N x i * bend N x j := by
    have s : ∑ i, ∑ j, (L.metric (a + x) i j : ℂ) * bend N x i * p j = ∑ i, ∑ j, (L.metric (a + x) i j : ℂ) * p i * bend N x j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [even (a + x) j i]; ring
    have t : ∑ i, (p i : ℂ) * ∑ j, 2 * (L.metric (a + x) i j : ℂ) * bend N x j = ∑ i, ∑ j, (L.metric (a + x) i j : ℂ) * p i * bend N x j + ∑ i, ∑ j, (L.metric (a + x) i j : ℂ) * bend N x i * p j := by
      rw [s]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [t]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, one_mul]
  have r1 : ∀ c : ι → ℝ, ∑ i, (p i : ℂ) * (2 * (c i : ℂ)) = ∑ i, 2 * ((c i : ℂ) * p i) := fun c => Finset.sum_congr rfl fun i _ => by ring
  have r2 : ∀ q : ι → ℝ, ∑ i, ∑ j, (p i * p j : ℂ) * (L.metric q i j : ℂ) = ∑ i, ∑ j, (L.metric q i j : ℂ) * p i * p j := fun q => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have r3 : ∑ i, 2 * (L.shift (a + x) i : ℂ) * bend N x i = ∑ i, 2 * ((L.shift (a + x) i : ℂ) * bend N x i) := Finset.sum_congr rfl fun i _ => by ring
  rw [r1, r1, r2, r2, r3]
  ring

theorem change_small {L : Law ι W} {n : ℕ} (o : L.Smooth n) {k : Set (ι → ℝ)} (kc : IsCompact k) (R : ℝ) (N : ι → ι → ℂ) (s : (ι × ι) ⊕ (ι ⊕ Unit)) : Small k R (change L N s) := by
  have le : (1 : WithTop ℕ∞) ≤ ((n + 3 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 1 ≤ n + 3)
  have cs : Continuous fun z : (ι → ℝ) × (ι → ℝ) => z.1 + z.2 := by fun_prop
  have cG : ∀ i j, Continuous fun z : (ι → ℝ) × (ι → ℝ) => (L.metric (z.1 + z.2) i j : ℂ) := fun i j => Complex.continuous_ofReal.comp ((o.metric i j).continuous.comp cs)
  have cb : ∀ i, Continuous fun z : (ι → ℝ) × (ι → ℝ) => (L.shift (z.1 + z.2) i : ℂ) := fun i => Complex.continuous_ofReal.comp ((o.shift i).continuous.comp cs)
  have cB : ∀ i, Continuous fun z : (ι → ℝ) × (ι → ℝ) => bend N z.2 i := fun i => by unfold bend; fun_prop
  have two : Bounded k R fun _ _ => (2 : ℂ) := bounded_of kc continuous_const
  have g1 : ∀ i j, Small k R fun a x => (L.metric (a + x) i j : ℂ) - L.metric a i j := fun i j => small_step kc R (c := fun q => L.metric q i j) ((o.metric i j).of_le le)
  have g2 : ∀ i, Small k R fun a x => (L.shift (a + x) i : ℂ) - L.shift a i := fun i => small_step kc R (c := fun q => L.shift q i) ((o.shift i).of_le le)
  have g3 : Small k R fun a x => (L.V (a + x) : ℂ) - L.V a := small_step kc R (o.V.of_le le)
  have b1 : ∀ i j, Small k R fun a x => (2 * (L.metric (a + x) i j : ℂ)) * bend N x j := fun i j => Small.mul (bounded_of kc (f := fun a x => 2 * (L.metric (a + x) i j : ℂ)) (continuous_const.mul (cG i j))) (small_bend N j)
  have b2 : ∀ i j, Small k R fun a x => ((L.metric (a + x) i j : ℂ) * bend N x i) * bend N x j := fun i j => Small.mul (bounded_of kc (f := fun a x => (L.metric (a + x) i j : ℂ) * bend N x i) ((cG i j).mul (cB i))) (small_bend N j)
  have b3 : ∀ i, Small k R fun a x => (2 * (L.shift (a + x) i : ℂ)) * bend N x i := fun i => Small.mul (bounded_of kc (f := fun a x => 2 * (L.shift (a + x) i : ℂ)) (continuous_const.mul (cb i))) (small_bend N i)
  rcases s with s | i | _
  · exact g1 s.1 s.2
  · exact (Small.sum (b1 i)).add (Small.mul two (g2 i))
  · exact ((Small.sum fun i => Small.sum (b2 i)).add (Small.sum b3)).add g3

theorem change_cont {L : Law ι W} {n : ℕ} (o : L.Smooth n) (N : ι → ι → ℂ) (s : (ι × ι) ⊕ (ι ⊕ Unit)) (a : ι → ℝ) : Continuous (change L N s a) := by
  have cG : ∀ i j, Continuous fun x : ι → ℝ => (L.metric (a + x) i j : ℂ) := fun i j => Complex.continuous_ofReal.comp ((o.metric i j).continuous.comp (by fun_prop))
  have cb : ∀ i, Continuous fun x : ι → ℝ => (L.shift (a + x) i : ℂ) := fun i => Complex.continuous_ofReal.comp ((o.shift i).continuous.comp (by fun_prop))
  have cV : Continuous fun x : ι → ℝ => (L.V (a + x) : ℂ) := Complex.continuous_ofReal.comp (o.V.continuous.comp (by fun_prop))
  have cB : ∀ i, Continuous fun x : ι → ℝ => bend N x i := fun i => by unfold bend; fun_prop
  rcases s with s | i | _
  · exact (cG s.1 s.2).sub continuous_const
  · show Continuous fun x => ∑ j, (2 * (L.metric (a + x) i j : ℂ)) * bend N x j + 2 * ((L.shift (a + x) i : ℂ) - L.shift a i)
    fun_prop
  · show Continuous fun x => ∑ i, ∑ j, ((L.metric (a + x) i j : ℂ) * bend N x i) * bend N x j + ∑ i, (2 * (L.shift (a + x) i : ℂ)) * bend N x i + ((L.V (a + x) : ℂ) - L.V a)
    fun_prop
end
end

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Anytime Anytrue Manystarts Manytones

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- What stands at each power of the momentum in the terms that have one more factor `κ = K⁻¹`. -/
noncomputable def rest (L : Law ι W) (N : ι → ι → ℂ) (R κ : ℝ) : (ι × ι) ⊕ (ι ⊕ Unit) → (ι → ℝ) → (ι → ℝ) → ℂ :=
  Sum.elim (fun _ _ _ => 0)
    (Sum.elim (fun i a x => (cut R (far x) : ℂ) * (Complex.I * L.first (a + x) i) + 4 * Complex.I * (cut₁ R (far x) : ℂ) * ∑ j, (L.metric (a + x) i j : ℂ) * x j)
      fun _ a x => (cut R (far x) : ℂ) * (Complex.I * (∑ i, ∑ j, (L.metric (a + x) i j : ℂ) * N i j + ∑ i, (L.first (a + x) i : ℂ) * bend N x i + 2 * L.fade (a + x)) - κ * L.tail (a + x)) - brim L κ R (a + x) 0 N x)

/-- The momentum in what the slopes of the cut add. -/
theorem brim_push {L : Law ι W} (even : ∀ q i j, L.metric q i j = L.metric q j i) (κ R : ℝ) (q p : ι → ℝ) (N : ι → ι → ℂ) (x : ι → ℝ) :
    brim L κ R q p N x = brim L κ R q 0 N x - ∑ i, (p i : ℂ) * (4 * Complex.I * (cut₁ R (far x) : ℂ) * ∑ j, (L.metric q i j : ℂ) * x j) := by
  have s : ∑ i, ∑ j, (L.metric q i j : ℂ) * (p j * x i) = ∑ i, ∑ j, (L.metric q i j : ℂ) * (p i * x j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [even q j i]
  have e : ∑ i, ∑ j, (L.metric q i j : ℂ) * (pace p N x i * x j + pace p N x j * x i) = ∑ i, ∑ j, (L.metric q i j : ℂ) * (pace 0 N x i * x j + pace 0 N x j * x i) + 2 * ∑ i, ∑ j, (L.metric q i j : ℂ) * (p i * x j) := by
    rw [two_mul]
    nth_rewrite 2 [← s]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [pace, Pi.zero_apply, Complex.ofReal_zero]
    ring
  have t : ∑ i, (p i : ℂ) * (4 * Complex.I * (cut₁ R (far x) : ℂ) * ∑ j, (L.metric q i j : ℂ) * x j) = 4 * Complex.I * (cut₁ R (far x) : ℂ) * ∑ i, ∑ j, (L.metric q i j : ℂ) * (p i * x j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [t, brim, brim, e]
  ring

/-- The terms with one more factor `K⁻¹`, sorted by the powers of the momentum. -/
theorem rest_sorted {L : Law ι W} (even : ∀ q i j, L.metric q i j = L.metric q j i) (N : ι → ι → ℂ) (R κ : ℝ) (p a x : ι → ℝ) :
    (cut R (far x) : ℂ) * (Complex.I * trace L (a + x) (pace p N x) N - κ * L.tail (a + x)) - brim L κ R (a + x) p N x = ∑ s, (power s p : ℂ) * rest L N R κ s a x := by
  rw [three_sums, brim_push even]
  simp only [power, rest, Sum.elim_inl, Sum.elim_inr, trace, pace, mul_zero, Finset.sum_const_zero, zero_add, Complex.ofReal_one, one_mul]
  have e : ∑ i, (L.first (a + x) i : ℂ) * (p i + bend N x i) = ∑ i, (p i : ℂ) * L.first (a + x) i + ∑ i, (L.first (a + x) i : ℂ) * bend N x i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have t : ∑ i, (p i : ℂ) * ((cut R (far x) : ℂ) * (Complex.I * L.first (a + x) i) + 4 * Complex.I * (cut₁ R (far x) : ℂ) * ∑ j, (L.metric (a + x) i j : ℂ) * x j)
      = (cut R (far x) : ℂ) * (Complex.I * ∑ i, (p i : ℂ) * L.first (a + x) i) + ∑ i, (p i : ℂ) * (4 * Complex.I * (cut₁ R (far x) : ℂ) * ∑ j, (L.metric (a + x) i j : ℂ) * x j) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, t]
  ring

theorem rest_joint {L : Law ι W} {n : ℕ} (o : L.Smooth n) (N : ι → ι → ℂ) (R : ℝ) (s : (ι × ι) ⊕ (ι ⊕ Unit)) : Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) => rest L N R z.1 s z.2.1 z.2.2 := by
  have cs : Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) => z.2.1 + z.2.2 := by fun_prop
  have cf : Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) => far z.2.2 := far_cont.comp (by fun_prop)
  have re : ∀ {c : (ι → ℝ) → ℝ}, Continuous c → Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) => (c (z.2.1 + z.2.2) : ℂ) := fun cc => Complex.continuous_ofReal.comp (cc.comp cs)
  have cG := fun i j => re (o.metric i j).continuous
  have c1 := fun i => re (o.first i).continuous
  have cd := re o.fade.continuous
  have ct := re o.tail.continuous
  have k0 : Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) => (cut R (far z.2.2) : ℂ) := Complex.continuous_ofReal.comp ((cut_cont R).comp cf)
  have k1 : Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) => (cut₁ R (far z.2.2) : ℂ) := Complex.continuous_ofReal.comp ((cut₁_cont R).comp cf)
  have cB : ∀ i, Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) => bend N z.2.2 i := fun i => by unfold bend; fun_prop
  have cb : Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) => brim L z.1 R (z.2.1 + z.2.2) 0 N z.2.2 := (brim_joint o R).comp (g := fun z : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ) => brim L z.1 R (z.2.1 + z.2.2.2.2) z.2.2.1 z.2.2.2.1 z.2.2.2.2) (f := fun z : ℝ × (ι → ℝ) × (ι → ℝ) => (z.1, z.2.1, (0 : ι → ℝ), N, z.2.2)) (by fun_prop)
  rcases s with s | i | _
  · exact continuous_const
  · show Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) => (cut R (far z.2.2) : ℂ) * (Complex.I * L.first (z.2.1 + z.2.2) i) + 4 * Complex.I * (cut₁ R (far z.2.2) : ℂ) * ∑ j, (L.metric (z.2.1 + z.2.2) i j : ℂ) * z.2.2 j
    have cx : ∀ j, Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) => (z.2.2 j : ℂ) := fun j => by fun_prop
    exact (k0.mul (continuous_const.mul (c1 i))).add ((continuous_const.mul k1).mul (continuous_finset_sum _ fun j _ => (cG i j).mul (cx j)))
  · have a1 : Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) => ∑ i, ∑ j, (L.metric (z.2.1 + z.2.2) i j : ℂ) * N i j := continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (cG i j).mul continuous_const
    have a2 : Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) => ∑ i, (L.first (z.2.1 + z.2.2) i : ℂ) * bend N z.2.2 i := continuous_finset_sum _ fun i _ => (c1 i).mul (cB i)
    have a3 : Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) => (z.1 : ℂ) * L.tail (z.2.1 + z.2.2) := (Complex.continuous_ofReal.comp continuous_fst).mul ct
    exact (k0.mul ((continuous_const.mul ((a1.add a2).add (continuous_const.mul cd))).sub a3)).sub cb

theorem rest_out {L : Law ι W} (N : ι → ι → ℂ) {R : ℝ} (R0 : 0 < R) (κ : ℝ) (s : (ι × ι) ⊕ (ι ⊕ Unit)) (a : ι → ℝ) {x : ι → ℝ} (h : R ^ 2 ≤ far x) : rest L N R κ s a x = 0 := by
  obtain ⟨z, z₁, z₂⟩ := cut_far R0 h
  rcases s with s | i | _
  · rfl
  · simp [rest, z, z₁]
  · simp [rest, z, brim_zero L κ R (a + x) 0 N z₁ z₂]

/-- **The equation tested with one packet.** Hamilton's function times the answer is the sum of three parts. In the first, the windows have a factor that is zero at the middle. The other two have a factor `1 / K`. -/
theorem off_one {L : Law ι W} {n : ℕ} (o : L.Smooth n) {K : ℝ} (K1 : 1 ≤ K) {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (even : ∀ i j, M₀ i j = M₀ j i) {R : ℝ} (R0 : 0 < R)
    {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) {S : Set (ι → ℝ)} (so : Obeys L K S Ψ) {a : ι → ℝ} (inside : Metric.closedBall a R ⊆ S) (p : ι → ℝ) :
    (ham L p a : ℂ) • begun K R M₀ Ψ a p [] = (-1 : ℂ) • (∫ q, (glow K M₀ p (q - a) * ∑ s, (power s p : ℂ) * ((cut R (far (q - a)) : ℂ) * change L (bar M₀) s a (q - a))) • Ψ q)
      + ((-(K : ℂ)⁻¹) • (∫ q, (glow K M₀ p (q - a) * ∑ s, (power s p : ℂ) * rest L (bar M₀) R K⁻¹ s a (q - a)) • Ψ q) + (-(2 * (K : ℂ)⁻¹)) • ∫ q, (glow K M₀ p (q - a) * (cut R (far (q - a)) : ℂ)) • L.energy q (Ψ q)) := by
  have K0 : 0 < K := by linarith
  have k : Look 0 (fun _ => a) (fun _ => p) (fun _ => M₀) := by
    obtain ⟨μ, μ0, hμ⟩ := hold_low pos
    exact ⟨continuousOn_const, continuousOn_const, continuousOn_const, fun _ _ => even, ⟨μ, μ0, fun _ _ x => hμ x⟩⟩
  have t := wave_tests R0 K 1 0 k (s := 0) ⟨le_rfl, le_rfl⟩
  have sub : tube 0 R (fun _ : ℝ => a) ⊆ S := by
    rintro _ ⟨⟨s, x⟩, ⟨-, hx⟩, rfl⟩
    refine inside ?_
    rw [mem_closedBall_zero_iff, abs_of_pos R0] at hx
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hx
  have eq := so _ _ _ ⟨t.cont, t.cont₁, t.cont₂, fun q hq => t.zero q fun h => hq (sub h), fun i q hq => t.zero₁ i q fun h => hq (sub h), fun i j q hq => t.zero₂ i j q fun h => hq (sub h), t.slope, t.slope₁⟩
  beta_reduce at eq
  have w : ∀ q, wave K R 1 0 p (bar M₀) (q - a) = glow K M₀ p (q - a) * (cut R (far (q - a)) : ℂ) := fun q => by rw [wave, one_mul, glow]
  have tu : ∀ q, turn L K (fun q => wave K R 1 0 p (bar M₀) (q - a)) (fun i q => wave₁ K R 1 0 p (bar M₀) i (q - a)) (fun i j q => mixed K R 1 0 p (bar M₀) i j (q - a)) q
      = -(ham L p a : ℂ) * (glow K M₀ p (q - a) * (cut R (far (q - a)) : ℂ)) + (-1) * (glow K M₀ p (q - a) * ∑ s, (power s p : ℂ) * ((cut R (far (q - a)) : ℂ) * change L (bar M₀) s a (q - a)))
        + (-(K : ℂ)⁻¹) * (glow K M₀ p (q - a) * ∑ s, (power s p : ℂ) * rest L (bar M₀) R K⁻¹ s a (q - a)) := fun q => by
    rw [turn_wave L K0.ne', w, ← rest_sorted o.even]
    have c : ∑ s, (power s p : ℂ) * ((cut R (far (q - a)) : ℂ) * change L (bar M₀) s a (q - a)) = (cut R (far (q - a)) : ℂ) * (symbol L q (pace p (bar M₀) (q - a)) - ham L p a) := by
      have := change_is o.even (bar M₀) p a (q - a)
      rw [add_sub_cancel] at this
      rw [this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [c, add_sub_cancel, ← glow, Complex.ofReal_inv]
    ring
  have cs : Continuous fun q : ι → ℝ => q - a := by fun_prop
  have cg := (glow_cont K M₀ p).comp cs
  have cc : Continuous fun q : ι → ℝ => (cut R (far (q - a)) : ℂ) := Complex.continuous_ofReal.comp ((cut_cont R).comp (far_cont.comp cs))
  have cr : ∀ s, Continuous fun q : ι → ℝ => rest L (bar M₀) R K⁻¹ s a (q - a) := fun s => (rest_joint o (bar M₀) R s).comp (f := fun q : ι → ℝ => (K⁻¹, a, q - a)) (by fun_prop)
  have ch : ∀ s, Continuous fun q : ι → ℝ => change L (bar M₀) s a (q - a) := fun s => (change_cont o (bar M₀) s a).comp cs
  have small : ∀ {g : (ι → ℝ) → ℂ}, Continuous g → (∀ q, R ^ 2 ≤ far (q - a) → g q = 0) → Integrable fun q => g q • Ψ q := fun c z => box_integrable (δ := R) (a := a) (c.smul cΨ) fun q hq => by rw [z q (box_far R0 (x := q - a) hq), zero_smul]
  have i0 : Integrable fun q => (glow K M₀ p (q - a) * (cut R (far (q - a)) : ℂ)) • Ψ q := small (cg.mul cc) fun q hq => by rw [(cut_far R0 hq).1]; simp
  have i1 : Integrable fun q => (glow K M₀ p (q - a) * ∑ s, (power s p : ℂ) * ((cut R (far (q - a)) : ℂ) * change L (bar M₀) s a (q - a))) • Ψ q :=
    small (cg.mul (continuous_finset_sum _ fun s _ => continuous_const.mul (cc.mul (ch s)))) fun q hq => by rw [(cut_far R0 hq).1]; simp
  have i2 : Integrable fun q => (glow K M₀ p (q - a) * ∑ s, (power s p : ℂ) * rest L (bar M₀) R K⁻¹ s a (q - a)) • Ψ q :=
    small (cg.mul (continuous_finset_sum _ fun s _ => continuous_const.mul (cr s))) fun q hq => by simp only [rest_out (bar M₀) R0 K⁻¹ _ a hq, mul_zero, Finset.sum_const_zero]
  have j0 := i0.smul (-(ham L p a : ℂ))
  have j1 := i1.smul (-1 : ℂ)
  have j2 := i2.smul (-(K : ℂ)⁻¹)
  have left : ∫ q, turn L K (fun q => wave K R 1 0 p (bar M₀) (q - a)) (fun i q => wave₁ K R 1 0 p (bar M₀) i (q - a)) (fun i j q => mixed K R 1 0 p (bar M₀) i j (q - a)) q • Ψ q
      = (-(ham L p a : ℂ)) • begun K R M₀ Ψ a p [] + (-1 : ℂ) • (∫ q, (glow K M₀ p (q - a) * ∑ s, (power s p : ℂ) * ((cut R (far (q - a)) : ℂ) * change L (bar M₀) s a (q - a))) • Ψ q) + (-(K : ℂ)⁻¹) • ∫ q, (glow K M₀ p (q - a) * ∑ s, (power s p : ℂ) * rest L (bar M₀) R K⁻¹ s a (q - a)) • Ψ q := by
    rw [begun_glow, ← integral_smul, ← integral_smul, ← integral_smul]
    have s1 := integral_add j0 j1
    have s2 := integral_add (j0.add j1) j2
    simp only [Pi.smul_apply, Pi.add_apply] at s1 s2
    rw [← s1, ← s2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    beta_reduce
    rw [tu, add_smul, add_smul, mul_smul (-(ham L p a : ℂ)), mul_smul (-1 : ℂ), mul_smul (-(K : ℂ)⁻¹)]
  rw [left] at eq
  simp only [w] at eq
  have e' := congrArg (fun y => (ham L p a : ℂ) • begun K R M₀ Ψ a p [] + y - (2 * (K : ℂ)⁻¹) • ∫ q, (glow K M₀ p (q - a) * (cut R (far (q - a)) : ℂ)) • L.energy q (Ψ q)) eq
  beta_reduce at e'
  rw [add_sub_cancel_right] at e'
  rw [← e']
  module
end
end

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Anytime Anytrue Manystarts Manytones Strongweak

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [DecidableEq ι] in
/-- The ball around a place of `k` lies in the set of points within `R` of `k`. -/
theorem ball_near {k : Set (ι → ℝ)} {R : ℝ} (R0 : 0 < R) {a : ι → ℝ} (ha : a ∈ k) : {q : ι → ℝ | far (q - a) ≤ R ^ 2} ⊆ Metric.cthickening R k := fun q hq => by
  refine Metric.closedBall_subset_cthickening ha R ?_
  have := in_ball (x := q - a) hq
  rwa [mem_closedBall_zero_iff, abs_of_pos R0, ← dist_eq_norm] at this

/-- The numbers for one law and one bounded set of places: how large the windows are. -/
theorem sizes {L : Law ι W} {n : ℕ} (o : L.Smooth n) {k : Set (ι → ℝ)} (kc : IsCompact k) (R : ℝ) (N : ι → ι → ℂ) :
    ∃ h₁ h₂ e, 0 ≤ h₁ ∧ 0 ≤ h₂ ∧ 0 ≤ e ∧ (∀ s, ∀ a ∈ k, ∀ x, far x ≤ R ^ 2 → ‖(cut R (far x) : ℂ) * change L N s a x‖ ≤ h₁ * √(far x)) ∧
      (∀ κ ∈ Icc (0 : ℝ) 1, ∀ s, ∀ a ∈ k, ∀ x, far x ≤ R ^ 2 → ‖rest L N R κ s a x‖ ≤ h₂) ∧ ∀ q ∈ Metric.cthickening R k, ‖L.energy q‖ ≤ e := by
  choose h h0 hh using change_small o kc R N
  choose g hg using fun s => (isCompact_Icc.prod (kc.prod (isCompact_closedBall (0 : ι → ℝ) |R|))).exists_bound_of_continuousOn (rest_joint o N R s).continuousOn
  obtain ⟨e, he⟩ := (kc.cthickening (r := R)).exists_bound_of_continuousOn o.energy.continuous.continuousOn
  refine ⟨∑ s, h s, ∑ s, |g s|, |e|, Finset.sum_nonneg fun s _ => h0 s, by positivity, abs_nonneg e, fun s a ha x hx => ?_, fun κ hκ s a ha x hx => ?_, fun q hq => (he q hq).trans (le_abs_self e)⟩
  · have c1 : ‖(cut R (far x) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact (cut_le R _).1
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) c1).trans ((hh s a ha x hx).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)))
    exact Finset.single_le_sum (f := h) (fun s _ => h0 s) (Finset.mem_univ s)
  · exact ((hg s (κ, a, x) ⟨hκ, ha, in_ball hx⟩).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun s => |g s|) (fun s _ => abs_nonneg _) (Finset.mem_univ s))

/-- **Starts off the rule, for all momenta.** Take a state that obeys a law without time at all points within `R` of the bounded set `k`. At each start of the grid with a place in `k`, multiply the answer by the value of Hamilton's function there, divided by `1 + |p|²`. The squares, added up over any finite number of starts, are at most `C / K` times the whole of the state near `k`. The number does not depend on the momenta, on the state, or on how the grid lies. -/
theorem off_rule [CompleteSpace W] {L : Law ι W} {n : ℕ} (o : L.Smooth n) {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (even : ∀ i j, M₀ i j = M₀ j i) {k : Set (ι → ℝ)} (kc : IsCompact k) {R : ℝ} (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → Obeys L K (Metric.cthickening R k) Ψ → ∀ (a₀ k₀ : ι → ℝ) (F : Finset ((ι → ℤ) × (ι → ℤ))), (∀ z ∈ F, spot K a₀ z.1 ∈ k) →
      ∑ z ∈ F, (ham L (push K R k₀ z.2) (spot K a₀ z.1) / (1 + ∑ i, push K R k₀ z.2 i ^ 2)) ^ 2 * ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 ≤ C / K * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
  obtain ⟨C, C0, hC⟩ := poly (W := W) pos R0 (power_le (ι := ι))
  obtain ⟨C', C0', hC'⟩ := windows_size (W := W) pos R0
  obtain ⟨h₁, h₂, e, h₁0, h₂0, e0, b₁, b₂, be⟩ := sizes o kc R (bar M₀)
  refine ⟨(C * h₁ + C * h₂ + 2 * C' * e) ^ 2, by positivity, fun K K1 Ψ cΨ so a₀ k₀ F hF => ?_⟩
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  have Bc : IsCompact (Metric.cthickening R k) := kc.cthickening
  obtain ⟨B, hB⟩ : ∃ B, B = Metric.cthickening R k := ⟨_, rfl⟩
  have near : ∀ z ∈ F, {q | far (q - spot K a₀ z.1) ≤ R ^ 2} ⊆ B := fun z hz => hB ▸ ball_near R0 (hF z hz)
  rw [← hB] at be Bc so ⊢
  have cE : Continuous fun q => L.energy q (Ψ q) := o.energy.continuous.clm_apply cΨ
  have iB : IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B := (by fun_prop : Continuous fun q => ‖Ψ q‖ ^ 2).continuousOn.integrableOn_compact Bc
  have iE : IntegrableOn (fun q => ‖L.energy q (Ψ q)‖ ^ 2) B := (by fun_prop : Continuous fun q => ‖L.energy q (Ψ q)‖ ^ 2).continuousOn.integrableOn_compact Bc
  have I0 : 0 ≤ ∫ q in B, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  have c1 : ∀ r, ‖(cut R r : ℂ)‖ ≤ 1 := fun r => by rw [Complex.norm_real]; exact (cut_le R r).1
  have cc : Continuous fun x : ι → ℝ => (cut R (far x) : ℂ) := Complex.continuous_ofReal.comp ((cut_cont R).comp far_cont)
  have κ01 : K⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ K1⟩
  have p₁ := hC K K1 Ψ cΨ a₀ k₀ F B Bc.measurableSet iB near (fun s a x => (cut R (far x) : ℂ) * change L (bar M₀) s a x) (fun s a => cc.mul (change_cont o (bar M₀) s a)) (fun s a x hx => by beta_reduce; rw [(cut_far R0 hx).1]; simp) h₁ h₁0 1 le_rfl
    fun s z hz x hx => by rw [pow_one]; exact b₁ s _ (hF z hz) x hx
  have p₂ := hC K K1 Ψ cΨ a₀ k₀ F B Bc.measurableSet iB near (rest L (bar M₀) R K⁻¹) (fun s a => (rest_joint o (bar M₀) R s).comp (f := fun x : ι → ℝ => (K⁻¹, a, x)) (by fun_prop)) (fun s a x hx => rest_out (bar M₀) R0 K⁻¹ s a hx) h₂ h₂0 0 zero_le_one
    fun s z hz x hx => by rw [pow_zero, mul_one]; exact b₂ _ κ01 s _ (hF z hz) x hx
  have p₃ := hC' K K1 (fun q => L.energy q (Ψ q)) a₀ k₀ F B Bc.measurableSet iE near (fun _ x => (cut R (far x) : ℂ)) (fun z _ => (cc.comp (by fun_prop)).smul cE) (fun a x hx => by beta_reduce; rw [(cut_far R0 hx).1, Complex.ofReal_zero]) 1 zero_le_one 0 zero_le_one
    fun z _ x _ => by rw [pow_zero, mul_one]; exact c1 _
  rw [pow_one] at p₁
  rw [pow_zero, div_one] at p₂ p₃
  rw [mul_one] at p₃
  have lE : √(∫ q in B, ‖L.energy q (Ψ q)‖ ^ 2) ≤ e * √(∫ q in B, ‖Ψ q‖ ^ 2) := by
    rw [← Real.sqrt_sq e0, ← Real.sqrt_mul (by positivity), ← integral_const_mul]
    refine Real.sqrt_le_sqrt (setIntegral_mono_on iE (iB.const_mul _) Bc.measurableSet fun q hq => ?_)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((L.energy q).le_opNorm _).trans (mul_le_mul_of_nonneg_right (be q hq) (norm_nonneg _))) 2
  have one : ∀ z ∈ F, (((1 + far (push K R k₀ z.2) : ℝ) : ℂ)⁻¹ * ham L (push K R k₀ z.2) (spot K a₀ z.1)) • begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []
      = (-1 : ℂ) • (((1 + far (push K R k₀ z.2) : ℝ) : ℂ)⁻¹ • ∫ q, (glow K M₀ (push K R k₀ z.2) (q - spot K a₀ z.1) * ∑ s, (power s (push K R k₀ z.2) : ℂ) * ((cut R (far (q - spot K a₀ z.1)) : ℂ) * change L (bar M₀) s (spot K a₀ z.1) (q - spot K a₀ z.1))) • Ψ q)
        + ((-(K : ℂ)⁻¹) • (((1 + far (push K R k₀ z.2) : ℝ) : ℂ)⁻¹ • ∫ q, (glow K M₀ (push K R k₀ z.2) (q - spot K a₀ z.1) * ∑ s, (power s (push K R k₀ z.2) : ℂ) * rest L (bar M₀) R K⁻¹ s (spot K a₀ z.1) (q - spot K a₀ z.1)) • Ψ q)
          + (-(2 * (K : ℂ)⁻¹)) • (((1 + far (push K R k₀ z.2) : ℝ) : ℂ)⁻¹ • ∫ q, (glow K M₀ (push K R k₀ z.2) (q - spot K a₀ z.1) * (cut R (far (q - spot K a₀ z.1)) : ℂ)) • L.energy q (Ψ q))) := fun z hz => by
    rw [mul_smul, off_one o K1 pos even R0 cΨ so (hB ▸ Metric.closedBall_subset_cthickening (hF z hz) R)]
    module
  have total : size F (fun z => (((1 + far (push K R k₀ z.2) : ℝ) : ℂ)⁻¹ * ham L (push K R k₀ z.2) (spot K a₀ z.1)) • begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []) ≤ (C * h₁ + C * h₂ + 2 * C' * e) / √K * √(∫ q in B, ‖Ψ q‖ ^ 2) := by
    rw [size_congr one]
    refine (size_add F _ _).trans ((add_le_add le_rfl (size_add F _ _)).trans ?_)
    rw [size_smul, size_smul, size_smul, norm_neg, norm_neg, norm_neg, norm_one, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg K0.le, Complex.norm_ofNat, one_mul]
    have less : ∀ z ∈ F, ‖((1 + far (push K R k₀ z.2) : ℝ) : ℂ)⁻¹ • ∫ q, (glow K M₀ (push K R k₀ z.2) (q - spot K a₀ z.1) * (cut R (far (q - spot K a₀ z.1)) : ℂ)) • L.energy q (Ψ q)‖ ≤ ‖∫ q, (glow K M₀ (push K R k₀ z.2) (q - spot K a₀ z.1) * (cut R (far (q - spot K a₀ z.1)) : ℂ)) • L.energy q (Ψ q)‖ := fun z _ => by
      have f0 := far_nonneg (push K R k₀ z.2)
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith))
    have p₃' := (size_mono less).trans (p₃.trans (mul_le_mul_of_nonneg_left lE C0'))
    have ir : K⁻¹ ≤ (√K)⁻¹ := by
      refine inv_anti₀ rK ?_
      have := Real.one_le_sqrt.mpr K1
      nlinarith [Real.mul_self_sqrt K0.le]
    obtain ⟨v, hv⟩ : ∃ v, v = √(∫ q in B, ‖Ψ q‖ ^ 2) := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; positivity
    rw [← hv] at p₁ p₂ p₃' ⊢
    calc _ ≤ C * (h₁ / √K) * v + ((√K)⁻¹ * (C * h₂ * v) + 2 * (√K)⁻¹ * (C' * (e * v))) := by
          refine add_le_add p₁ (add_le_add (mul_le_mul ir p₂ (size_nonneg F _) (by positivity)) (mul_le_mul (by linarith) p₃' (size_nonneg F _) (by positivity)))
      _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have sq := pow_le_pow_left₀ (size_nonneg F _) total 2
  rw [size_sq, mul_pow, div_pow, Real.sq_sqrt K0.le, Real.sq_sqrt I0] at sq
  refine (Finset.sum_congr rfl fun z _ => ?_).trans_le sq
  have f : ∑ i, push K R k₀ z.2 i ^ 2 = far (push K R k₀ z.2) := rfl
  rw [f, norm_smul, mul_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_eq_inv_mul]
end
end

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Anytime Anytrue Manystarts Manytones Strongweak

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [DecidableEq ι] in
/-- The momenta of the grid that are not larger than `ρ` are finitely many. -/
theorem slow_few {K R : ℝ} (K0 : 0 < K) (R0 : 0 < R) (k₀ : ι → ℝ) {ρ : ℝ} (ρ0 : 0 ≤ ρ) : {n : ι → ℤ | ∑ i, push K R k₀ n i ^ 2 ≤ ρ ^ 2}.Finite := by
  have π0 := Real.pi_pos
  obtain ⟨G, -, all⟩ := few_all ρ0 (h := Real.pi / (2 * R * K)) (by positivity) k₀
  refine G.finite_toSet.subset fun n hn => all n fun i => abs_le_of_sq_le_sq ?_ ρ0
  exact (Finset.single_le_sum (f := fun i => push K R k₀ n i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hn

/-- A sum over finitely many sets together is at most the sum of the sums. -/
theorem few_sum {α X : Type*} [DecidableEq α] [DecidableEq X] {u : α → ℝ} (u0 : ∀ z, 0 ≤ u z) (J : X → Finset α) (S : Finset X) : ∑ z ∈ S.biUnion J, u z ≤ ∑ x ∈ S, ∑ z ∈ J x, u z := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have := Finset.sum_union_inter (s₁ := J a) (s₂ := S.biUnion J) (f := u)
    have := Finset.sum_nonneg fun z (_ : z ∈ J a ∩ S.biUnion J) => u0 z
    linarith

/-- **The share of the starts off the rule.** The starts with a momentum of at most `ρ` at which Hamilton's function is larger than `δ` carry at most the share `C (1 + ρ²)² / (δ² K)` of the state. -/
theorem off_share [CompleteSpace W] {L : Law ι W} {n : ℕ} (o : L.Smooth n) {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (even : ∀ i j, M₀ i j = M₀ j i) {k : Set (ι → ℝ)} (kc : IsCompact k) {R : ℝ} (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → Obeys L K (Metric.cthickening R k) Ψ → ∀ (a₀ k₀ : ι → ℝ) (F : Finset ((ι → ℤ) × (ι → ℤ))), (∀ z ∈ F, spot K a₀ z.1 ∈ k) →
      ∀ ρ δ : ℝ, 0 < δ → (∀ z ∈ F, ∑ i, push K R k₀ z.2 i ^ 2 ≤ ρ ^ 2 ∧ δ < |ham L (push K R k₀ z.2) (spot K a₀ z.1)|) →
        ∑ z ∈ F, ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 ≤ C * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K) * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
  obtain ⟨C, C0, hC⟩ := off_rule (W := W) o pos even kc R0
  refine ⟨C, C0, fun K K1 Ψ cΨ so a₀ k₀ F hF ρ δ δ0 bad => ?_⟩
  have K0 : 0 < K := by linarith
  have low : (δ / (1 + ρ ^ 2)) ^ 2 * ∑ z ∈ F, ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 ≤ C / K * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans (hC K K1 Ψ cΨ so a₀ k₀ F hF)
    have f0 : 0 ≤ ∑ i, push K R k₀ z.2 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨b₁, b₂⟩ := bad z hz
    rw [← sq_abs (ham L _ _ / _), abs_div, abs_of_pos (by positivity : 0 < 1 + ∑ i, push K R k₀ z.2 i ^ 2)]
    gcongr
  have := mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ ((1 + ρ ^ 2) / δ) ^ 2)
  refine (Eq.trans_le ?_ this).trans_eq ?_
  · field_simp
  · field_simp

/-- **Most of the weight is near the rule.** Take finitely many laws without time, all obeyed by the state `Ψ` at the points within `R` of a bounded set `k`. Let the slopes of the state, each with one factor `1 / K`, be together at most `P²` times the state there. Let `F` be places of the grid in `k` that contain all places near `Q`. Then a fixed part of the state on `Q` is at most what the good starts say, and an error. The good starts have a place in `F`, a momentum of at most `ρ`, and a value of each Hamilton's function of at most `δ`. They are finitely many. The error is `C (P² + 1 / K) / ρ² + C (1 + ρ²)² / (δ² K)` times the state near `k`. -/
theorem most_weight [CompleteSpace W] {X : Type*} [Finite X] {L : X → Law ι W} {n : ℕ} (o : ∀ x, (L x).Smooth n) {M₀ : ι → ι → ℂ} (pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (even : ∀ i j, M₀ i j = M₀ j i) {k : Set (ι → ℝ)} (kc : IsCompact k) {R : ℝ} (R0 : 0 < R) :
    ∃ c C K₀, 0 < c ∧ 0 ≤ C ∧ 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (U : Set (ι → ℝ)) (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W), IsOpen U → Metric.cthickening R k ⊆ U → Continuous Ψ → (∀ i, ContinuousOn (Ψ₁ i) U) → (∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) → (∀ x, Obeys (L x) K (Metric.cthickening R k) Ψ) →
      ∀ P : ℝ, ∑ i, ∫ q in Metric.cthickening R k, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 →
        ∀ (a₀ k₀ : ι → ℝ) (Q : Set (ι → ℝ)), IsCompact Q → ∀ F : Finset (ι → ℤ), (∀ m ∈ F, spot K a₀ m ∈ k) → (∀ m : ι → ℤ, (∃ q ∈ Q, far (q - spot K a₀ m) ≤ Fintype.card ι / K) → m ∈ F) →
          ∀ ρ δ : ℝ, 0 < ρ → 0 < δ → ∃ G : Finset ((ι → ℤ) × (ι → ℤ)), (∀ z, z ∈ G ↔ z.1 ∈ F ∧ ∑ i, push K R k₀ z.2 i ^ 2 ≤ ρ ^ 2 ∧ ∀ x, |ham (L x) (push K R k₀ z.2) (spot K a₀ z.1)| ≤ δ) ∧
            c * ∫ q in Q, ‖Ψ q‖ ^ 2 ≤ ∑ z ∈ G, ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 + (C * (P ^ 2 + 1 / K) / ρ ^ 2 + C * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K)) * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨c, K₀, c0, K₀1, all⟩ := nothing_missed (W := W) M₀ R0
  obtain ⟨C₁, C₁0, fast⟩ := fast_share (W := W) pos even R0
  choose D D0 off using fun x => off_share (W := W) (o x) pos even kc R0
  have S0 : 0 ≤ ∑ x, D x := Finset.sum_nonneg fun x _ => D0 x
  refine ⟨c, C₁ + ∑ x, D x, K₀, c0, by positivity, K₀1, fun K hK U Ψ Ψ₁ Uo BU cΨ cΨ₁ slope so P hP a₀ k₀ Q cQ F inK hF ρ δ ρ0 δ0 => ?_⟩
  have K1 : 1 ≤ K := K₀1.trans hK
  have K0 : 0 < K := by linarith
  have Bc : IsCompact (Metric.cthickening R k) := kc.cthickening
  obtain ⟨B, hB⟩ : ∃ B, B = Metric.cthickening R k := ⟨_, rfl⟩
  have near : ∀ m ∈ F, {q | far (q - spot K a₀ m) ≤ R ^ 2} ⊆ B := fun m hm => hB ▸ ball_near R0 (inK m hm)
  have off' := fun x => off x K K1 Ψ cΨ (so x) a₀ k₀
  rw [← hB] at Bc BU hP off' ⊢
  have iB : IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B := (by fun_prop : Continuous fun q => ‖Ψ q‖ ^ 2).continuousOn.integrableOn_compact Bc
  have iB₁ : ∀ i, IntegrableOn (fun q => ‖Ψ₁ i q‖ ^ 2) B := fun i => (((cΨ₁ i).mono BU).norm.pow 2).integrableOn_compact Bc
  have I0 : 0 ≤ ∫ q in B, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  obtain ⟨u, hu⟩ : ∃ u : (ι → ℤ) × (ι → ℤ) → ℝ, u = fun z => ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 := ⟨_, rfl⟩
  have u0 : ∀ z, 0 ≤ u z := fun z => by rw [hu]; positivity
  have slow := slow_few K0 R0 k₀ ρ0.le
  refine ⟨(F ×ˢ slow.toFinset).filter fun z => ∀ x, |ham (L x) (push K R k₀ z.2) (spot K a₀ z.1)| ≤ δ, fun z => by simp [and_assoc], ?_⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (F ×ˢ slow.toFinset).filter fun z => ∀ x, |ham (L x) (push K R k₀ z.2) (spot K a₀ z.1)| ≤ δ := ⟨_, rfl⟩
  have memG : ∀ z, z.1 ∈ F → ∑ i, push K R k₀ z.2 i ^ 2 ≤ ρ ^ 2 → (∀ x, |ham (L x) (push K R k₀ z.2) (spot K a₀ z.1)| ≤ δ) → z ∈ G := fun z h₁ h₂ h₃ => by
    rw [hG, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset]
    exact ⟨⟨h₁, h₂⟩, h₃⟩
  rw [← hG]
  obtain ⟨E, hE⟩ : ∃ E, E = C₁ * (P ^ 2 + 1 / K) / ρ ^ 2 * (∫ q in B, ‖Ψ q‖ ^ 2) + ∑ x, D x * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K) * ∫ q in B, ‖Ψ q‖ ^ 2 := ⟨_, rfl⟩
  -- the sum over finitely many momenta
  have part : ∀ T : Finset (ι → ℤ), ∑ n ∈ T, ∑ m ∈ F, u (m, n) ≤ ∑ z ∈ G, u z + E := fun T => by
    rw [Finset.sum_comm, ← Finset.sum_product]
    obtain ⟨H, hH⟩ : ∃ H, H = (F ×ˢ T).filter fun z => ρ ^ 2 < ∑ i, push K R k₀ z.2 i ^ 2 := ⟨_, rfl⟩
    obtain ⟨J, hJ⟩ : ∃ J : X → Finset ((ι → ℤ) × (ι → ℤ)), J = fun x => (F ×ˢ T).filter fun z => ∑ i, push K R k₀ z.2 i ^ 2 ≤ ρ ^ 2 ∧ δ < |ham (L x) (push K R k₀ z.2) (spot K a₀ z.1)| := ⟨_, rfl⟩
    have cover : F ×ˢ T ⊆ G ∪ (H ∪ Finset.univ.biUnion J) := fun z hz => by
      have zF := (Finset.mem_product.mp hz).1
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_biUnion]
      rcases lt_or_ge (ρ ^ 2) (∑ i, push K R k₀ z.2 i ^ 2) with h | h
      · exact Or.inr (Or.inl (by rw [hH]; exact Finset.mem_filter.mpr ⟨hz, h⟩))
      · by_cases g : ∀ x, |ham (L x) (push K R k₀ z.2) (spot K a₀ z.1)| ≤ δ
        · exact Or.inl (memG z zF h g)
        · push_neg at g
          obtain ⟨x, hx⟩ := g
          exact Or.inr (Or.inr ⟨x, Finset.mem_univ x, by rw [hJ]; exact Finset.mem_filter.mpr ⟨hz, h, hx⟩⟩)
    have two : ∀ S S' : Finset ((ι → ℤ) × (ι → ℤ)), ∑ z ∈ S ∪ S', u z ≤ ∑ z ∈ S, u z + ∑ z ∈ S', u z := fun S S' => by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun z _ => u0 z)
    have hH' : ∑ z ∈ H, u z ≤ C₁ * (P ^ 2 + 1 / K) / ρ ^ 2 * ∫ q in B, ‖Ψ q‖ ^ 2 := by
      rw [hu]
      refine fast K K1 U Ψ Ψ₁ Uo cΨ cΨ₁ slope a₀ k₀ H B Bc.measurableSet BU iB iB₁ (fun z hz => ?_) P ρ ρ0 hP fun z hz => ?_
      · rw [hH] at hz
        exact near _ (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
      · rw [hH] at hz
        exact (Finset.mem_filter.mp hz).2
    have hJ' : ∀ x, ∑ z ∈ J x, u z ≤ D x * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K) * ∫ q in B, ‖Ψ q‖ ^ 2 := fun x => by
      rw [hu]
      refine off' x (J x) (fun z hz => ?_) ρ δ δ0 fun z hz => ?_
      · rw [hJ] at hz
        exact inK _ (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
      · rw [hJ] at hz
        exact (Finset.mem_filter.mp hz).2
    have union : ∑ z ∈ Finset.univ.biUnion J, u z ≤ ∑ x, ∑ z ∈ J x, u z := few_sum u0 J _
    calc _ ≤ ∑ z ∈ G ∪ (H ∪ Finset.univ.biUnion J), u z := Finset.sum_le_sum_of_subset_of_nonneg cover fun z _ _ => u0 z
      _ ≤ ∑ z ∈ G, u z + (∑ z ∈ H, u z + ∑ z ∈ Finset.univ.biUnion J, u z) := (two _ _).trans (add_le_add le_rfl (two _ _))
      _ ≤ ∑ z ∈ G, u z + E := by
          rw [hE]
          exact add_le_add le_rfl (add_le_add hH' (union.trans (Finset.sum_le_sum fun x _ => hJ' x)))
  obtain ⟨sum, whole⟩ := all K hK Ψ cΨ a₀ k₀ Q cQ F hF
  have e : ∑ m ∈ F, ∑' n : ι → ℤ, ‖begun K R M₀ Ψ (spot K a₀ m) (push K R k₀ n) []‖ ^ 2 = ∑' n : ι → ℤ, ∑ m ∈ F, u (m, n) := by
    rw [hu]
    exact (Summable.tsum_finsetSum fun m _ => sum m).symm
  have bound : ∑' n : ι → ℤ, ∑ m ∈ F, u (m, n) ≤ ∑ z ∈ G, u z + E := by
    have s : Summable fun n : ι → ℤ => ∑ m ∈ F, u (m, n) := by rw [hu]; exact summable_sum fun m _ => sum m
    exact s.tsum_le_of_sum_le part
  refine whole.trans (e.trans_le (bound.trans ?_))
  have uG : ∑ z ∈ G, u z = ∑ z ∈ G, ‖begun K R M₀ Ψ (spot K a₀ z.1) (push K R k₀ z.2) []‖ ^ 2 := by rw [hu]
  rw [uG, hE]
  refine add_le_add le_rfl ?_
  have s : ∑ x, D x * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K) * ∫ q in B, ‖Ψ q‖ ^ 2 = (∑ x, D x) * (1 + ρ ^ 2) ^ 2 / (δ ^ 2 * K) * ∫ q in B, ‖Ψ q‖ ^ 2 := by
    rw [Finset.sum_mul, Finset.sum_div, Finset.sum_mul]
  rw [s, add_mul]
  refine add_le_add ?_ ?_ <;> gcongr <;> linarith
end
end

#print axioms size_nonneg
#print axioms size_sq
#print axioms size_mono
#print axioms size_congr
#print axioms size_add
#print axioms size_zero
#print axioms size_sum
#print axioms size_smul
#print axioms glow_cont
#print axioms glow_size
#print axioms glow_push
#print axioms begun_glow
#print axioms places_far
#print axioms windows
#print axioms windows_size
#print axioms ball_compact
#print axioms cut_back
#print axioms cut₁_back
#print axioms four
#print axioms push_out
#print axioms one_push
#print axioms fast_starts
#print axioms fast_share
#print axioms in_ball
#print axioms bounded_of
#print axioms Small.add
#print axioms Small.sum
#print axioms Small.mul
#print axioms small_bend
#print axioms small_step
#print axioms poly
#print axioms power_le
#print axioms three_sums
#print axioms change_is
#print axioms change_small
#print axioms change_cont
#print axioms brim_push
#print axioms rest_sorted
#print axioms rest_joint
#print axioms rest_out
#print axioms off_one
#print axioms ball_near
#print axioms sizes
#print axioms off_rule
#print axioms slow_few
#print axioms few_sum
#print axioms off_share
#print axioms most_weight
end Wholeweight
