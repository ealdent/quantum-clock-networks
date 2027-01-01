import Fieldwaves
import Manytones
import Strongweak

/- **Smooth functions as sums of plane waves, and a solution near a point.**

The plane waves are `exp (i θ k f)` with `θ = π / (2 δ)`, for all rows `k` of `n` whole numbers.

**What is proved.** Take a function of the size and of `n` fields that has `2 n + 2` orders and is zero outside a bounded set. The sizes of its tones, times `(1 + |k|) ^ 2`, have bounds that can be added up, and the bounds are the same at all sizes (`look_sum`). This also holds for functions whose values are operators. In a box with the half width `δ` around the bounded set the function is the sum of its tones (`back`, `back_at`, `back_op`). With `Fieldwaves` this gives a solution of `∑ Ψ_xx - Ψ_aa = B Ψ` near any size `a₀`, up to any distance `ρ`, for any potential `B` and any start with `2 n + 2` orders (`near`).

**What this does not show.** The number `2 n + 2` of orders is enough for the proof, and it is not shown that so many are needed. The solution in `near` solves the equation only up to the distance `ρ`; the solution for all sizes and all fields is in `Fieldexists`. -/
namespace Fieldtones
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Fieldwaves
open Fieldenergy (join join_zero join_succ join_all join_size join_place join_cont)

/-! ### Part A. Numbers that can be added up over all tones -/

/-- The inverse squares can be added up. -/
theorem squares : Summable fun m : ℕ => ((1 + (m : ℝ)) ^ 2)⁻¹ := by
  refine summable_of_sum_range_le (c := 2) (fun m => by positivity) fun N => ?_
  have : ∑ m ∈ Finset.range N, ((1 + (m : ℝ)) ^ 2)⁻¹ ≤ 2 - 2 * ((N : ℝ) + 1)⁻¹ := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      push_cast
      have e : ((1 + (N : ℝ)) ^ 2)⁻¹ ≤ 2 * ((N : ℝ) + 1)⁻¹ - 2 * ((N : ℝ) + 1 + 1)⁻¹ := by
        rw [← sub_nonneg]
        have : 2 * ((N : ℝ) + 1)⁻¹ - 2 * ((N : ℝ) + 1 + 1)⁻¹ - ((1 + (N : ℝ)) ^ 2)⁻¹ = N / ((N + 1) ^ 2 * (N + 1 + 1)) := by field_simp; ring
        rw [this]; positivity
      linarith
  have h : 0 ≤ 2 * ((N : ℝ) + 1)⁻¹ := by positivity
  linarith

/-- The same over all whole numbers. -/
theorem squares_all : Summable fun m : ℤ => ((1 + |(m : ℝ)|) ^ 2)⁻¹ :=
  Summable.of_nat_of_neg (by simpa using squares) (by simpa using squares)

variable {n : ℕ}

/-- **A high enough power of the size of a tone can be added up.** -/
theorem many (n : ℕ) : Summable fun k : Fin n → ℤ => ((1 + ‖k‖) ^ (2 * n))⁻¹ := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑' m : ℤ, ((1 + |(m : ℝ)|) ^ 2)⁻¹ := ⟨_, rfl⟩
  have pos : ∀ m : ℤ, 0 ≤ ((1 + |(m : ℝ)|) ^ 2)⁻¹ := fun m => by positivity
  have P : Summable fun k : Fin n → ℤ => ∏ x, ((1 + |(k x : ℝ)|) ^ 2)⁻¹ := by
    refine summable_of_sum_le (c := S ^ n) (fun k => Finset.prod_nonneg fun x _ => pos _) fun F => ?_
    have sub : F ⊆ Fintype.piFinset fun x => F.image fun k => k x := fun k hk => Fintype.mem_piFinset.mpr fun x => Finset.mem_image_of_mem _ hk
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun k _ _ => Finset.prod_nonneg fun x _ => pos _).trans ?_
    rw [← Finset.prod_univ_sum (fun x => F.image fun k => k x) fun (_ : Fin n) (m : ℤ) => ((1 + |(m : ℝ)|) ^ 2)⁻¹]
    refine (Finset.prod_le_prod (fun x _ => Finset.sum_nonneg fun m _ => pos m) fun x _ => (?_ : _ ≤ S)).trans (le_of_eq (by simp))
    rw [hS]
    exact squares_all.sum_le_tsum _ fun m _ => pos m
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) P
  rw [Finset.prod_inv_distrib]
  refine inv_anti₀ (Finset.prod_pos fun x _ => by positivity) ?_
  have : ∀ x ∈ Finset.univ, (1 + |(k x : ℝ)|) ^ 2 ≤ (1 + ‖k‖) ^ 2 := fun x _ => by
    have h : |(k x : ℝ)| ≤ ‖k‖ := by
      have := norm_le_pi_norm k x
      rwa [Int.norm_eq_abs] at this
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine (Finset.prod_le_prod (fun x _ => by positivity) this).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-- The weight of a tone. -/
noncomputable def load (k : Fin n → ℤ) : ℝ := (1 + ‖k‖) ^ 2

theorem load_one (k : Fin n → ℤ) : 1 ≤ load k := one_le_pow₀ (by linarith [norm_nonneg k])

theorem load_add (k l : Fin n → ℤ) : load (k + l) ≤ load k * load l := by
  rw [load, load, load, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  nlinarith [norm_add_le k l, mul_nonneg (norm_nonneg k) (norm_nonneg l)]

/-- The square of the speed is at most a number times the weight. -/
theorem load_pace (θ : ℝ) (k : Fin n → ℤ) : pace θ k ^ 2 ≤ (θ ^ 2 * n + 1) * load k := by
  rw [pace_sq]
  have h : ∑ x, (k x : ℝ) ^ 2 ≤ n * load k := by
    have : ∀ x ∈ Finset.univ, (k x : ℝ) ^ 2 ≤ load k := fun x _ => by
      have h := norm_le_pi_norm k x
      rw [Int.norm_eq_abs] at h
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    simpa using Finset.sum_le_sum this
  have := mul_le_mul_of_nonneg_left h (sq_nonneg θ)
  have := load_one k
  linarith

/-! ### Part B. Smooth functions have small high tones -/

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The sum of `g` with the tone `k`, at the size `a`. -/
noncomputable def look (θ : ℝ) (g : (Fin (n + 1) → ℝ) → F) (k : Fin n → ℤ) (a : ℝ) : F := ∫ f : Fin n → ℝ, tone θ (-k) f • g (join a f)

omit [NormedSpace ℂ F] in
/-- The field values of a bounded set. -/
theorem shade {K : Set (Fin (n + 1) → ℝ)} {g : (Fin (n + 1) → ℝ) → F} (z : ∀ q ∉ K, g q = 0) (a : ℝ)  : ∀ f ∉ tail '' K, g (join a f) = 0 := fun _ hf => z _ fun h => hf ⟨_, h, rfl⟩

/-- The tones are continuous in the size. -/
theorem look_cont (θ : ℝ) {K : Set (Fin (n + 1) → ℝ)} (Kc : IsCompact K) {g : (Fin (n + 1) → ℝ) → F} (c : Continuous g) (z : ∀ q ∉ K, g q = 0) (k : Fin n → ℤ) : Continuous (look θ g k) := by
  have e : look θ g k = fun a => ∫ f in tail '' K, tone θ (-k) f • g (join a f) := funext fun a =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun f hf => by rw [shade z a f hf, smul_zero]).symm
  rw [e]
  have t := tone_cont θ (-k)
  exact continuous_parametric_integral_of_continuous (f := fun a f => tone θ (-k) f • g (join a f)) (by fun_prop) (Kc.image tail_cont)

/-- A slope of `g` is a factor at its tones. -/
theorem look_step (θ : ℝ) [CompleteSpace F] {K : Set (Fin (n + 1) → ℝ)} (Kc : IsCompact K) {x : Fin n} {g D : (Fin (n + 1) → ℝ) → F} (c : Continuous g) (c' : Continuous D) (slo : Slope (along x.succ) g D) (z : ∀ q ∉ K, g q = 0) (z' : ∀ q ∉ K, D q = 0) (k : Fin n → ℤ) (a : ℝ) :
    ‖mark θ k x‖ * ‖look θ g k a‖ = ‖look θ D k a‖ := by
  have kc : IsCompact (tail '' K) := Kc.image tail_cont
  have t := tone_cont θ (-k)
  have y := fun f hf => shade z a f hf
  have y' := fun f hf => shade z' a f hf
  have i1 : Integrable fun f => mark θ (-k) x • tone θ (-k) f • g (join a f) := (by fun_prop : Continuous fun f => mark θ (-k) x • tone θ (-k) f • g (join a f)).integrable_of_hasCompactSupport (HasCompactSupport.intro kc fun f hf => by simp only [y f hf, smul_zero])
  have i2 : Integrable fun f => tone θ (-k) f • D (join a f) := (by fun_prop : Continuous fun f => tone θ (-k) f • D (join a f)).integrable_of_hasCompactSupport (HasCompactSupport.intro kc fun f hf => by simp only [y' f hf, smul_zero])
  have no := no_slope kc (e := along x) (f := fun f => tone θ (-k) f • g (join a f)) (f' := fun f => tone θ (-k) f • D (join a f) + mark θ (-k) x • tone θ (-k) f • g (join a f)) (by fun_prop) (by fun_prop) (fun f hf => by simp only [y f hf, smul_zero]) (fun f hf => by simp only [y f hf, y' f hf, smul_zero, add_zero]) fun f => by
      have l := slo (join a f)
      simp only [join_place] at l
      have := (tone_slope θ (-k) x f).smul l
      simpa only [zero_smul, add_zero, smul_smul] using this
  rw [integral_add i2 i1, integral_smul] at no
  have e : mark θ (-k) x • look θ g k a = -look θ D k a := eq_neg_of_add_eq_zero_right no
  have e' := congrArg norm e
  rw [norm_smul, norm_neg] at e'
  rw [← e', mark, mark, Pi.neg_apply, Int.cast_neg, mul_neg, norm_neg]

/-- **Each slope of `g` makes the high tones smaller.** -/
theorem look_less (θ : ℝ) [CompleteSpace F] {K : Set (Fin (n + 1) → ℝ)} (Kc : IsCompact K) (m : ℕ) (x : Fin n) : ∀ {g : (Fin (n + 1) → ℝ) → F}, ContDiff ℝ m g → (∀ q ∉ K, g q = 0) → ∃ C, 0 ≤ C ∧ ∀ k a, ‖mark θ k x‖ ^ m * ‖look θ g k a‖ ≤ C := by
  have kc : IsCompact (tail '' K) := Kc.image tail_cont
  induction m with
  | zero =>
    intro g s z
    obtain ⟨M, hM⟩ := Kc.exists_bound_of_continuousOn s.continuous.continuousOn
    have hM' : ∀ q, ‖g q‖ ≤ |M| := fun q => by
      by_cases h : q ∈ K
      · exact (hM q h).trans (le_abs_self M)
      · rw [z q h, norm_zero]; exact abs_nonneg M
    refine ⟨|M| * volume.real (tail '' K), by positivity, fun k a => ?_⟩
    rw [pow_zero, one_mul, look, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun f hf => by rw [shade z a f hf, smul_zero]]
    exact norm_setIntegral_le_of_norm_le_const kc.measure_lt_top fun f _ => by rw [norm_smul, tone_norm, one_mul]; exact hM' _
  | succ m ih =>
    intro g s z
    have s1 : ContDiff ℝ 1 g := s.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    have sg : ContDiff ℝ m fun q => fderiv ℝ g q (along x.succ) := (s.fderiv_right (by norm_cast)).clm_apply contDiff_const
    have slo : Slope (along x.succ) g fun q => fderiv ℝ g q (along x.succ) := fun q => by
      have d : HasFDerivAt g (fderiv ℝ g q) (q + (0 : ℝ) • along x.succ) := by
        rw [zero_smul, add_zero]
        exact (s1.differentiable le_rfl q).hasFDerivAt
      have l : HasDerivAt (fun t : ℝ => q + t • along x.succ) (along x.succ) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (along x.succ)).const_add q
      exact d.comp_hasDerivAt 0 l
    have z' : ∀ q ∉ K, fderiv ℝ g q (along x.succ) = 0 := fun q hq => Fieldenergy.slope_out (slo q) (Filter.eventually_of_mem (Kc.isClosed.isOpen_compl.mem_nhds hq) z)
    obtain ⟨C, C0, hC⟩ := ih sg z'
    refine ⟨C, C0, fun k a => ?_⟩
    rw [pow_succ, mul_assoc, look_step θ Kc s.continuous sg.continuous slo z z']
    exact hC k a

/-- The largest part of a tone. -/
theorem size_pow (k : Fin n → ℤ) {m : ℕ} (m0 : m ≠ 0) : ‖k‖ ^ m ≤ ∑ x, |(k x : ℝ)| ^ m := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · have : ‖k‖ = 0 := by rw [Subsingleton.elim k 0, norm_zero]
    rw [this, zero_pow m0]
    exact Finset.sum_nonneg fun _ _ => by positivity
  · obtain ⟨x, hx⟩ := Finite.exists_max fun x => ‖k x‖
    have le : ‖k‖ ≤ |(k x : ℝ)| := by
      rw [← Int.norm_eq_abs]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hx
    exact (pow_le_pow_left₀ (norm_nonneg k) le m).trans (Finset.single_le_sum (f := fun x => |(k x : ℝ)| ^ m) (fun _ _ => by positivity) (Finset.mem_univ x))

/-- **All tones of a smooth function with bounded support are small together.** The bound holds at all sizes. -/
theorem look_all {θ : ℝ} (θ0 : 0 < θ) [CompleteSpace F] {K : Set (Fin (n + 1) → ℝ)} (Kc : IsCompact K) {m : ℕ} (m0 : m ≠ 0) {g : (Fin (n + 1) → ℝ) → F} (s : ContDiff ℝ m g) (z : ∀ q ∉ K, g q = 0) : ∃ C, 0 ≤ C ∧ ∀ k a, ‖look θ g k a‖ ≤ C * ((1 + ‖k‖) ^ m)⁻¹ := by
  choose C C0 hC using fun x : Fin n => look_less θ Kc m x s z
  obtain ⟨M, M0, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ k a, ‖look θ g k a‖ ≤ M := by
    obtain ⟨M, hM⟩ := Kc.exists_bound_of_continuousOn s.continuous.continuousOn
    have hM' : ∀ q, ‖g q‖ ≤ |M| := fun q => by
      by_cases h : q ∈ K
      · exact (hM q h).trans (le_abs_self M)
      · rw [z q h, norm_zero]; exact abs_nonneg M
    refine ⟨|M| * volume.real (tail '' K), by positivity, fun k a => ?_⟩
    rw [look, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun f hf => by rw [shade z a f hf, smul_zero]]
    exact norm_setIntegral_le_of_norm_le_const (Kc.image tail_cont).measure_lt_top fun f _ => by rw [norm_smul, tone_norm, one_mul]; exact hM' _
  refine ⟨2 ^ m * (M + (θ ^ m)⁻¹ * ∑ x, C x), mul_nonneg (by positivity) (add_nonneg M0 (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => C0 x))), fun k a => ?_⟩
  have L0 := norm_nonneg (look θ g k a)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have e : ∀ x, ‖mark θ k x‖ ^ m = θ ^ m * |(k x : ℝ)| ^ m := fun x => by
    rw [← mul_pow, mark, show Complex.I * θ * k x = Complex.I * ((θ * k x : ℝ) : ℂ) by push_cast; ring, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos θ0]
  have h1 : θ ^ m * (‖k‖ ^ m * ‖look θ g k a‖) ≤ ∑ x, C x := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (size_pow k m0) L0) (by positivity : 0 ≤ θ ^ m)
    refine this.trans ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have := hC x k a
    rw [e] at this
    linarith
  have h2 : ‖k‖ ^ m * ‖look θ g k a‖ ≤ (θ ^ m)⁻¹ * ∑ x, C x := by rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]; exact h1
  have h3 : (1 + ‖k‖) ^ m ≤ 2 ^ m * (1 + ‖k‖ ^ m) := by
    have k0 := norm_nonneg k
    have a1 : (1 + ‖k‖) ^ m ≤ (2 * max 1 ‖k‖) ^ m := pow_le_pow_left₀ (by positivity) (by linarith [le_max_left 1 ‖k‖, le_max_right 1 ‖k‖]) m
    rw [mul_pow] at a1
    refine a1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases max_cases 1 ‖k‖ with h | h
    · rw [h.1, one_pow]; linarith [pow_nonneg k0 m]
    · rw [h.1]; linarith
  calc ‖look θ g k a‖ * (1 + ‖k‖) ^ m ≤ ‖look θ g k a‖ * (2 ^ m * (1 + ‖k‖ ^ m)) := mul_le_mul_of_nonneg_left h3 L0
    _ = 2 ^ m * (‖look θ g k a‖ + ‖k‖ ^ m * ‖look θ g k a‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hM k a) h2) (by positivity)

/-- **The tones of a function with `2 n + 2` orders and bounded support, times the weight, can be added up.** -/
theorem look_sum {θ : ℝ} (θ0 : 0 < θ) [CompleteSpace F] {K : Set (Fin (n + 1) → ℝ)} (Kc : IsCompact K) {g : (Fin (n + 1) → ℝ) → F} (s : ContDiff ℝ (2 * n + 2 : ℕ) g) (z : ∀ q ∉ K, g q = 0) : ∃ β : (Fin n → ℤ) → ℝ, (∀ k a, ‖look θ g k a‖ ≤ β k) ∧ Summable fun k => load k * β k := by
  obtain ⟨C, C0, hC⟩ := look_all θ0 Kc (by omega) s z
  refine ⟨_, hC, ((many n).mul_left C).congr fun k => ?_⟩
  have : (1 + ‖k‖) ≠ 0 := by positivity
  rw [load, pow_add]
  field_simp
end

/-! ### Part C. A function is the sum of its tones -/

section
variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The sum of `Φ` with the tone `k`. -/
noncomputable def heard (θ : ℝ) (Φ : (Fin n → ℝ) → W) (k : Fin n → ℤ) : W := ∫ f, tone θ (-k) f • Φ f

/-- The real part of the product with `c`, as a linear map. -/
noncomputable def against (c : W) : W →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ c).restrictScalars ℝ)

theorem against_apply (c v : W) : against c v = (⟪c, v⟫_ℂ).re := rfl

/-- The real part of a product, by the squares. -/
theorem by_squares (u v : W) : (⟪u, v⟫_ℂ).re = (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) / 4 := by
  have a := norm_add_sq (𝕜 := ℂ) u v
  have b := norm_sub_sq (𝕜 := ℂ) u v
  simp only [RCLike.re_to_complex] at a b
  rw [a, b]; ring

/-- The opposite tone on the other side of the product. -/
theorem tone_flip (θ : ℝ) (k : Fin n → ℤ) (f : Fin n → ℝ) (u v : W) : (⟪u, tone θ k f • v⟫_ℂ).re = against v (tone θ (-k) f • u) := by
  have e : (starRingEnd ℂ) (tone θ (-k) f) = tone θ k f := by
    rw [tone, ← Complex.exp_conj, tone]
    congr 1
    simp only [map_mul, map_sum, Complex.conj_I, Complex.conj_ofReal, Pi.neg_apply, Int.cast_neg, map_neg, map_intCast]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [against_apply, ← Complex.conj_re ⟪v, _⟫_ℂ, inner_conj_symm, inner_smul_left, inner_smul_right, e]

variable {δ : ℝ}

/-- A continuous function that is zero outside a box can be added up. -/
theorem boxed {X : Type*} [NormedAddCommGroup X] {g : (Fin n → ℝ) → X} (c : Continuous g) (z : ∀ f, (∃ x, δ < |f x|) → g f = 0) : Integrable g :=
  Manytones.box_integrable (a := 0) c fun f h => z f (by simpa using h)

/-- **The squares of all tones add up to the whole.** -/
theorem heard_all [CompleteSpace W] (δ0 : 0 < δ) {Φ : (Fin n → ℝ) → W} (c : Continuous Φ) (z : ∀ f, (∃ x, δ < |f x|) → Φ f = 0) : HasSum (fun k => ‖heard (Real.pi / (2 * δ)) Φ k‖ ^ 2) ((4 * δ) ^ n * ∫ f, ‖Φ f‖ ^ 2) := by
  have h := Manytones.all_tones δ0 (a := 0) c fun f h => z f (by simpa using h)
  rw [Fintype.card_fin] at h
  refine h.congr_fun fun k => ?_
  rw [heard]
  congr 3
  funext f
  congr 1
  rw [tone]
  congr 1
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- The same for the products of two functions. -/
theorem heard_two [CompleteSpace W] (δ0 : 0 < δ) {Φ h : (Fin n → ℝ) → W} (c : Continuous Φ) (z : ∀ f, (∃ x, δ < |f x|) → Φ f = 0) (c' : Continuous h) (z' : ∀ f, (∃ x, δ < |f x|) → h f = 0) :
    HasSum (fun k => (⟪heard (Real.pi / (2 * δ)) Φ k, heard (Real.pi / (2 * δ)) h k⟫_ℂ).re) ((4 * δ) ^ n * ∫ f, (⟪Φ f, h f⟫_ℂ).re) := by
  have t := fun k => tone_cont (n := n) (Real.pi / (2 * δ)) k
  have i : ∀ k, Integrable fun f => tone (Real.pi / (2 * δ)) (-k) f • Φ f := fun k => boxed (δ := δ) ((t _).smul c) fun f hf => by simp only [z f hf, smul_zero]
  have i' : ∀ k, Integrable fun f => tone (Real.pi / (2 * δ)) (-k) f • h f := fun k => boxed (δ := δ) ((t _).smul c') fun f hf => by simp only [z' f hf, smul_zero]
  have p := heard_all δ0 (c.add c') fun f hf => by rw [z f hf, z' f hf, add_zero]
  have m := heard_all δ0 (c.sub c') fun f hf => by rw [z f hf, z' f hf, sub_zero]
  have ep : ∀ k, heard (Real.pi / (2 * δ)) (fun f => Φ f + h f) k = heard (Real.pi / (2 * δ)) Φ k + heard (Real.pi / (2 * δ)) h k := fun k => by
    rw [heard, heard, heard, ← integral_add (i k) (i' k)]
    simp only [smul_add]
  have em : ∀ k, heard (Real.pi / (2 * δ)) (fun f => Φ f - h f) k = heard (Real.pi / (2 * δ)) Φ k - heard (Real.pi / (2 * δ)) h k := fun k => by
    rw [heard, heard, heard, ← integral_sub (i k) (i' k)]
    simp only [smul_sub]
  have s := (p.sub m).div_const 4
  simp only [ep, em, ← by_squares] at s
  convert s using 1
  have j1 : Integrable fun f => ‖Φ f + h f‖ ^ 2 := boxed (δ := δ) (by fun_prop) fun f hf => by simp only [z f hf, z' f hf, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have j2 : Integrable fun f => ‖Φ f - h f‖ ^ 2 := boxed (δ := δ) (by fun_prop) fun f hf => by simp only [z f hf, z' f hf, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  simp only [by_squares]
  rw [integral_div]
  rw [integral_sub j1 j2]; ring

/-- The sum of the tones with the numbers `c k`. -/
noncomputable def series (θ : ℝ) (c : (Fin n → ℤ) → W) (f : Fin n → ℝ) : W := ∑' k, tone θ k f • c k

theorem series_cont [CompleteSpace W] (θ : ℝ) {c : (Fin n → ℤ) → W} (s : Summable fun k => ‖c k‖) : Continuous (series θ c) :=
  sum_cont (fun k => (tone_cont θ k).smul continuous_const) fun _ => ⟨_, s, fun k f _ => by rw [norm_smul, tone_norm, one_mul]⟩

/-- A product with a sum of tones. -/
theorem series_sum [CompleteSpace W] (θ : ℝ) {c : (Fin n → ℤ) → W} (s : Summable fun k => ‖c k‖) {h : (Fin n → ℝ) → W} (ch : Continuous h) (z : ∀ f, (∃ x, δ < |f x|) → h f = 0) :
    HasSum (fun k => (⟪heard θ h k, c k⟫_ℂ).re) (∫ f, (⟪h f, series θ c f⟫_ℂ).re) := by
  have t := fun k => tone_cont (n := n) θ k
  have i : ∀ k, Integrable fun f => tone θ (-k) f • h f := fun k => boxed (δ := δ) ((t _).smul ch) fun f hf => by simp only [z f hf, smul_zero]
  have ih : Integrable h := boxed (δ := δ) ch z
  have e : ∀ k f, (⟪h f, tone θ k f • c k⟫_ℂ).re = against (c k) (tone θ (-k) f • h f) := fun k f => tone_flip θ k f _ _
  have le : ∀ k f, ‖(⟪h f, tone θ k f • c k⟫_ℂ).re‖ ≤ ‖h f‖ * ‖c k‖ := fun k f => by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (le_of_eq ?_))
    rw [norm_smul, tone_norm, one_mul]
  have I : ∀ k, Integrable fun f => (⟪h f, tone θ k f • c k⟫_ℂ).re := fun k => by
    simp only [e]
    exact (against (c k)).integrable_comp (i k)
  have S : Summable fun k => ∫ f, ‖(⟪h f, tone θ k f • c k⟫_ℂ).re‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_) (s.mul_left (∫ f, ‖h f‖))
    rw [← integral_mul_const]
    exact integral_mono (I k).norm (ih.norm.mul_const _) (le k)
  have H := hasSum_integral_of_summable_integral_norm I S
  have l : ∀ k, ∫ f, (⟪h f, tone θ k f • c k⟫_ℂ).re = (⟪heard θ h k, c k⟫_ℂ).re := fun k => by
    simp only [e]
    rw [(against (c k)).integral_comp_comm (i k), against_apply, ← Complex.conj_re, inner_conj_symm]
    rfl
  have r : ∀ f, ∑' k, (⟪h f, tone θ k f • c k⟫_ℂ).re = (⟪h f, series θ c f⟫_ℂ).re := fun f => by
    have su : Summable fun k => tone θ k f • c k := s.of_norm_bounded fun k => by rw [norm_smul, tone_norm, one_mul]
    exact ((against (h f)).map_tsum su).symm
  simp only [l, r] at H
  exact H

/-- **A continuous function that is zero outside a box is the sum of its tones in this box,** if its tones can be added up. -/
theorem back [CompleteSpace W] (δ0 : 0 < δ) {Φ : (Fin n → ℝ) → W} (c : Continuous Φ) (z : ∀ f, (∃ x, δ < |f x|) → Φ f = 0) (s : Summable fun k => ‖heard (Real.pi / (2 * δ)) Φ k‖) {f : Fin n → ℝ} (hf : f ∈ Metric.ball 0 δ) :
    series (Real.pi / (2 * δ)) (fun k => (((4 * δ) ^ n)⁻¹ : ℝ) • heard (Real.pi / (2 * δ)) Φ k) f = Φ f := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.pi / (2 * δ) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (4 * δ) ^ n := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  have s' : Summable fun k => ‖(D⁻¹ : ℝ) • heard θ Φ k‖ := by
    simp only [norm_smul, hθ]
    exact s.mul_left _
  have cs := series_cont θ s'
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = Strongweak.box 0 (0 : Fin n → ℝ) δ := ⟨_, rfl⟩
  have cχ : Continuous χ := by rw [hχ]; exact (Strongweak.box_smooth 0 0 δ).continuous
  have χ0 : ∀ f, 0 ≤ χ f := fun f => by rw [hχ]; exact Strongweak.box_nonneg 0 0 δ f
  have zχ : ∀ f : Fin n → ℝ, (∃ x, δ < |f x|) → χ f = 0 := fun f ⟨x, hx⟩ => by
    rw [hχ]
    refine Strongweak.box_zero 0 δ0.le fun h => ?_
    have := (norm_le_pi_norm f x).trans (mem_closedBall_zero_iff.mp h)
    rw [Real.norm_eq_abs] at this
    linarith
  rw [← hθ, ← hD]
  obtain ⟨g, hg⟩ : ∃ g, g = series θ fun k => (D⁻¹ : ℝ) • heard θ Φ k := ⟨_, rfl⟩
  rw [← hg] at cs ⊢
  have ch : Continuous fun f => χ f • (Φ f - g f) := by fun_prop
  have zh : ∀ f : Fin n → ℝ, (∃ x, δ < |f x|) → χ f • (Φ f - g f) = 0 := fun f hf => by rw [zχ f hf, zero_smul]
  have h1 := (heard_two δ0 ch zh c z).mul_left D⁻¹
  have h2 := series_sum (δ := δ) θ s' ch zh
  rw [← hg] at h2
  rw [← hθ, ← hD, ← mul_assoc, inv_mul_cancel₀ D0.ne', one_mul] at h1
  have e : ∀ u v : W, (⟪u, (D⁻¹ : ℝ) • v⟫_ℂ).re = D⁻¹ * (⟪u, v⟫_ℂ).re := fun u v => by
    rw [← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul]
  simp only [e] at h2
  have same := h1.unique h2
  have j1 : Integrable fun f => (⟪χ f • (Φ f - g f), Φ f⟫_ℂ).re := boxed (δ := δ) (Complex.continuous_re.comp (ch.inner c)) fun f hf => by rw [zh f hf, inner_zero_left, Complex.zero_re]
  have j2 : Integrable fun f => (⟪χ f • (Φ f - g f), g f⟫_ℂ).re := boxed (δ := δ) (Complex.continuous_re.comp (ch.inner cs)) fun f hf => by rw [zh f hf, inner_zero_left, Complex.zero_re]
  have none : ∫ f, χ f * ‖Φ f - g f‖ ^ 2 = 0 := by
    have : ∀ f, χ f * ‖Φ f - g f‖ ^ 2 = (⟪χ f • (Φ f - g f), Φ f⟫_ℂ).re - (⟪χ f • (Φ f - g f), g f⟫_ℂ).re := fun f => by
      rw [← Complex.sub_re, ← inner_sub_right, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
      norm_cast
    simp only [this]
    rw [integral_sub j1 j2, same, sub_self]
  have cq : Continuous fun f => χ f * ‖Φ f - g f‖ ^ 2 := by fun_prop
  have nn : 0 ≤ fun f => χ f * ‖Φ f - g f‖ ^ 2 := fun f => mul_nonneg (χ0 f) (sq_nonneg _)
  have all := (Continuous.ae_eq_iff_eq volume cq continuous_const).mp ((integral_eq_zero_iff_of_nonneg nn (boxed (δ := δ) cq fun f hf => by rw [zχ f hf, zero_mul])).mp none)
  have at' : χ f * ‖Φ f - g f‖ ^ 2 = 0 := congrFun all f
  have pos : 0 < χ f := by rw [hχ]; exact Strongweak.box_pos 0 hf
  have := (mul_eq_zero.mp at').resolve_left pos.ne'
  exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))).symm
end

/-! ### Part D. A solution near a point -/

section
variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [CompleteSpace W] in
/-- The weighted bounds without the weight. -/
theorem light {F : Type*} [NormedAddCommGroup F] {c : (Fin n → ℤ) → F} {β : (Fin n → ℤ) → ℝ} (le : ∀ k, ‖c k‖ ≤ β k) (s : Summable fun k => load k * β k) : Summable (fun k => load k * ‖c k‖) ∧ Summable fun k => ‖c k‖ := by
  have l0 : ∀ k : Fin n → ℤ, 0 ≤ load k := fun k => zero_le_one.trans (load_one k)
  have a : Summable fun k => load k * ‖c k‖ := Summable.of_nonneg_of_le (fun k => mul_nonneg (l0 k) (norm_nonneg _)) (fun k => mul_le_mul_of_nonneg_left (le k) (l0 k)) s
  exact ⟨a, Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => le_mul_of_one_le_left (norm_nonneg _) (load_one k)) a⟩

variable {δ : ℝ} {K : Set (Fin (n + 1) → ℝ)}

/-- **A smooth function with bounded support is the sum of its tones, at each size.** -/
theorem back_at (δ0 : 0 < δ) (Kδ : ∀ q ∈ K, ‖tail q‖ ≤ δ) {g : (Fin (n + 1) → ℝ) → W} (c : Continuous g) (z : ∀ q ∉ K, g q = 0) {β : (Fin n → ℤ) → ℝ} (le : ∀ k a, ‖look (Real.pi / (2 * δ)) g k a‖ ≤ β k) (s : Summable fun k => load k * β k) (a : ℝ) {f : Fin n → ℝ} (hf : f ∈ Metric.ball 0 δ) :
    ∑' k, tone (Real.pi / (2 * δ)) k f • ((((4 * δ) ^ n)⁻¹ : ℝ) • look (Real.pi / (2 * δ)) g k a) = g (join a f) := by
  have z' : ∀ f : Fin n → ℝ, (∃ x, δ < |f x|) → g (join a f) = 0 := fun f ⟨x, hx⟩ => z _ fun h => by
    have h1 := Kδ _ h
    rw [tail_join] at h1
    have h2 := norm_le_pi_norm f x
    rw [Real.norm_eq_abs] at h2
    linarith
  exact back δ0 (Φ := fun f => g (join a f)) (by fun_prop) z' (light (fun k => le k a) s).2 hf

/-- The same for an operator. -/
theorem back_op (δ0 : 0 < δ) (Kc : IsCompact K) (Kδ : ∀ q ∈ K, ‖tail q‖ ≤ δ) {B : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (c : Continuous B) (z : ∀ q ∉ K, B q = 0) {β : (Fin n → ℤ) → ℝ} (le : ∀ k a, ‖look (Real.pi / (2 * δ)) B k a‖ ≤ β k) (s : Summable fun k => load k * β k) {q : Fin (n + 1) → ℝ} (hq : tail q ∈ Metric.ball 0 δ) (u : W) :
    whole (Real.pi / (2 * δ)) (fun k a => (((4 * δ) ^ n)⁻¹ : ℝ) • look (Real.pi / (2 * δ)) B k a) q u = B q u := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.pi / (2 * δ) := ⟨_, rfl⟩
  rw [← hθ] at le ⊢
  have e : ∀ k a, look θ (fun q => B q u) k a = look θ B k a u := fun k a => by
    have t := tone_cont θ (-k)
    have i : Integrable fun f => tone θ (-k) f • B (join a f) := (by fun_prop : Continuous fun f => tone θ (-k) f • B (join a f)).integrable_of_hasCompactSupport (HasCompactSupport.intro (Kc.image tail_cont) fun f hf => by rw [shade z a f hf, smul_zero])
    rw [look, look, ContinuousLinearMap.integral_apply i]
    rfl
  have b := back_at δ0 Kδ (g := fun q => B q u) (by fun_prop) (fun q hq => by simp only [z q hq, ContinuousLinearMap.zero_apply]) (β := fun k => β k * ‖u‖) (fun k a => by
    rw [← hθ, e]
    exact ((look θ B k a).le_opNorm u).trans (mul_le_mul_of_nonneg_right (le k a) (norm_nonneg u))) ((s.mul_right ‖u‖).congr fun k => by ring) (q 0) hq
  have j : join (q 0) (tail q) = q := join_all q
  rw [j, ← hθ] at b
  refine Eq.trans ?_ b
  rw [whole]
  have sm : Summable fun k => tone θ k (tail q) • ((((4 * δ) ^ n)⁻¹ : ℝ) • look θ B k (q 0)) := by
    refine ((light (fun k => le k (q 0)) s).2.mul_left |((4 * δ) ^ n)⁻¹|).of_norm_bounded fun k => ?_
    rw [norm_smul, tone_norm, one_mul, norm_smul, Real.norm_eq_abs]
  have m := ((ContinuousLinearMap.apply ℂ W) u).map_tsum sm
  refine m.trans (tsum_congr fun k => ?_)
  rw [e]; rfl

/-- **A solution in a box.** The potential `1 + B` and the start have `2 n + 2` orders, and `B` and the start are zero outside the box. Then there is a function with two slopes that solves the equation where the field is in the box, and has the given start there. -/
theorem in_box (δ0 : 0 < δ) (Kc : IsCompact K) (Kδ : ∀ q ∈ K, ‖tail q‖ ≤ δ) {B : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (sB : ContDiff ℝ (2 * n + 2 : ℕ) B) (zB : ∀ q ∉ K, B q = 0) {g h : (Fin (n + 1) → ℝ) → W}
    (sg : ContDiff ℝ (2 * n + 2 : ℕ) g) (zg : ∀ q ∉ K, g q = 0) (sh : ContDiff ℝ (2 * n + 2 : ℕ) h) (zh : ∀ q ∉ K, h q = 0) (a₀ : ℝ) :
    ∃ Ψ Ψ₁ Ψ₂, Two Ψ Ψ₁ Ψ₂ ∧ (∀ q, tail q ∈ Metric.ball 0 δ → ∑ i : Fin n, Ψ₂ i.succ i.succ q - Ψ₂ 0 0 q = Ψ q + B q (Ψ q)) ∧
      ∀ f ∈ Metric.ball 0 δ, Ψ (join a₀ f) = g (join a₀ f) ∧ Ψ₁ 0 (join a₀ f) = h (join a₀ f) := by
  have θ0 : 0 < Real.pi / (2 * δ) := by positivity
  obtain ⟨β, leβ, sβ⟩ := look_sum θ0 Kc sB zB
  obtain ⟨γ, leγ, sγ⟩ := look_sum θ0 Kc sg zg
  obtain ⟨η, leη, sη⟩ := look_sum θ0 Kc sh zh
  obtain ⟨D, hD⟩ : ∃ D, D = ((4 * δ) ^ n)⁻¹ := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  have T : Tones load (pace (Real.pi / (2 * δ))) (fun k => D * β k) (fun k a => D • look (Real.pi / (2 * δ)) B k a) (fun k => D • look (Real.pi / (2 * δ)) g k a₀) (fun k => D • look (Real.pi / (2 * δ)) h k a₀) ((Real.pi / (2 * δ)) ^ 2 * n + 1) :=
    { w1 := load_one
      sub := load_add
      ω1 := pace_one _
      ωw := load_pace _
      cont := fun k => (look_cont _ Kc sB.continuous zB k).const_smul D
      le := fun k a => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg D0]; exact mul_le_mul_of_nonneg_left (leβ k a) D0
      sumb := (sβ.mul_left D).congr fun k => by ring
      sumx := ((light (fun k => leγ k a₀) sγ).1.mul_left D).congr fun k => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg D0]; ring
      sumy := ((light (fun k => leη k a₀) sη).1.mul_left D).congr fun k => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg D0]; ring }
  obtain ⟨Ψ, Ψ₁, Ψ₂, two, eq, s0, s1⟩ := waves T a₀
  refine ⟨Ψ, Ψ₁, Ψ₂, two, fun q hq => ?_, fun f hf => ⟨?_, ?_⟩⟩
  · rw [eq q, hD, back_op δ0 Kc Kδ sB.continuous zB leβ sβ hq]
  · rw [s0, hD]; exact back_at δ0 Kδ sg.continuous zg leγ sγ a₀ hf
  · rw [s1, hD]; exact back_at δ0 Kδ sh.continuous zh leη sη a₀ hf

/-- **A solution near a point, for any smooth potential and any smooth start.** The equation and the start hold at all points up to the distance `ρ` from the size `a₀` and the field zero. -/
theorem near {B : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (sB : ContDiff ℝ (2 * n + 2 : ℕ) B) {φ₀ φ₁ : (Fin n → ℝ) → W} (s₀ : ContDiff ℝ (2 * n + 2 : ℕ) φ₀) (s₁ : ContDiff ℝ (2 * n + 2 : ℕ) φ₁) (a₀ : ℝ) {ρ : ℝ} (ρ0 : 0 ≤ ρ) :
    ∃ Ψ Ψ₁ Ψ₂, Two Ψ Ψ₁ Ψ₂ ∧ (∀ q ∈ Metric.closedBall (join a₀ 0) ρ, ∑ i : Fin n, Ψ₂ i.succ i.succ q - Ψ₂ 0 0 q = B q (Ψ q)) ∧
      ∀ f ∈ Metric.closedBall 0 ρ, Ψ (join a₀ f) = φ₀ f ∧ Ψ₁ 0 (join a₀ f) = φ₁ f := by
  obtain ⟨χ, K, sχ, χ1, Kc, KU, z⟩ := Strongweak.cut (Metric.isOpen_ball (x := join a₀ (0 : Fin n → ℝ)) (ε := ρ + 1)) (isCompact_closedBall (join a₀ 0) ρ) (Metric.closedBall_subset_ball (by linarith)) (2 * n + 2)
  have st : ContDiff ℝ (2 * n + 2 : ℕ) (tail : (Fin (n + 1) → ℝ) → Fin n → ℝ) := contDiff_pi.mpr fun x => contDiff_apply ℝ ℝ x.succ
  have far : ∀ (q : Fin (n + 1) → ℝ) {r : ℝ}, 0 ≤ r → dist q (join a₀ 0) ≤ r → ‖tail q‖ ≤ r := fun q r r0 h => (pi_norm_le_iff_of_nonneg r0).mpr fun x => by
    have := (dist_le_pi_dist q (join a₀ 0) x.succ).trans h
    rwa [Real.dist_eq, join_succ, Pi.zero_apply, sub_zero] at this
  obtain ⟨Ψ, Ψ₁, Ψ₂, two, eq, st'⟩ := in_box (δ := ρ + 1) (by linarith) Kc (fun q hq => far q (by linarith) (le_of_lt (KU hq))) (B := fun q => χ q • (B q - 1)) (sχ.smul (sB.sub contDiff_const)) (fun q hq => by simp only [z q hq, zero_smul])
    (g := fun q => χ q • φ₀ (tail q)) (h := fun q => χ q • φ₁ (tail q)) (sχ.smul (s₀.comp st)) (fun q hq => by simp only [z q hq, zero_smul]) (sχ.smul (s₁.comp st)) (fun q hq => by simp only [z q hq, zero_smul]) a₀
  refine ⟨Ψ, Ψ₁, Ψ₂, two, fun q hq => ?_, fun f hf => ?_⟩
  · rw [eq q (mem_ball_zero_iff.mpr ((far q ρ0 hq).trans_lt (by linarith))), χ1 q hq, one_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, add_sub_cancel]
  · have hj : join a₀ f ∈ Metric.closedBall (join a₀ 0) ρ := by
      rw [Metric.mem_closedBall, dist_pi_le_iff ρ0]
      refine fun i => Fin.cases ?_ (fun x => ?_) i
      · rw [join_zero, join_zero, dist_self]; exact ρ0
      · rw [join_succ, join_succ]; exact (dist_le_pi_dist f 0 x).trans hf
    have := st' f (Metric.closedBall_subset_ball (by linarith) hf)
    simpa only [χ1 _ hj, one_smul, tail_join] using this
end

#print axioms squares
#print axioms squares_all
#print axioms many
#print axioms load_one
#print axioms load_add
#print axioms load_pace
#print axioms shade
#print axioms look_cont
#print axioms look_step
#print axioms look_less
#print axioms size_pow
#print axioms look_all
#print axioms look_sum
#print axioms against_apply
#print axioms by_squares
#print axioms tone_flip
#print axioms boxed
#print axioms heard_all
#print axioms heard_two
#print axioms series_cont
#print axioms series_sum
#print axioms back
#print axioms light
#print axioms back_at
#print axioms back_op
#print axioms in_box
#print axioms near
end Fieldtones
