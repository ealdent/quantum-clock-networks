import Extent
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/- Sums of plane waves, cut off by a bell curve, come close to every state. -/
namespace Spans
open Kasner MeasureTheory Filter Metric Flight
open scoped Topology ComplexConjugate

variable {I : Type*} [Fintype I]

/-- The plane wave with the wave numbers `k`. -/
noncomputable def plane (k : I → ℝ) (x : I → ℝ) : ℂ := Complex.exp ((∑ i, k i * x i : ℝ) * Complex.I)

/-- The finite sums of plane waves. -/
def sums (I : Type*) [Fintype I] : Submodule ℂ ((I → ℝ) → ℂ) := Submodule.span ℂ (Set.range plane)

/-- The place on a circle for each quantity. Here the quantities from `-R` to `R` go round once. -/
noncomputable def wind (R : ℝ) (x : I → ℝ) (i : I) : Circle := Circle.exp (Real.pi * x i / R)

noncomputable def unwind (R : ℝ) (w : I → Circle) (i : I) : ℝ := R / Real.pi * Complex.arg (w i)

omit [Fintype I] in
theorem unwind_wind {R : ℝ} (R0 : 0 < R) {x : I → ℝ} (h : ∀ i, |x i| < R) : unwind R (wind R x) = x := funext fun i => by
  have p := Real.pi_pos
  have a := abs_lt.mp (h i)
  have e : Complex.arg (Circle.exp (Real.pi * x i / R)) = Real.pi * x i / R := Circle.arg_exp (by rw [lt_div_iff₀ R0]; nlinarith) (by rw [div_le_iff₀ R0]; nlinarith)
  show R / Real.pi * Complex.arg (Circle.exp (Real.pi * x i / R)) = x i
  rw [e]; field_simp

omit [Fintype I] in
theorem at_cont (i : I) : Continuous fun w : I → Circle => ((w i : Circle) : ℂ) := continuous_subtype_val.comp (continuous_apply i)

/-- A state, looked at on the circles. -/
theorem round {R ρ : ℝ} (ρ0 : 0 ≤ ρ) (hR : ρ < R) {f : (I → ℝ) → ℂ} (cf : Continuous f) (out : ∀ x, ρ < ‖x‖ → f x = 0) : Continuous fun w : I → Circle => f (unwind R w) := by
  have R0 : 0 < R := ρ0.trans_lt hR
  have p := Real.pi_pos
  rw [continuous_iff_continuousAt]
  intro w
  by_cases h : ∀ i, ((w i : Circle) : ℂ) ∈ Complex.slitPlane
  · refine cf.continuousAt.comp (f := fun w => unwind R w) (continuousAt_pi.mpr fun i => ?_)
    exact continuousAt_const.mul ((Complex.continuousAt_arg (h i)).comp (f := fun w : I → Circle => ((w i : Circle) : ℂ)) (at_cont i).continuousAt)
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    have q : Real.pi * ρ / R < Real.pi := by rw [div_lt_iff₀ R0]; nlinarith
    have far : ∀ᶠ v : I → Circle in 𝓝 w, ((v i : Circle) : ℂ).re < Real.cos (Real.pi * ρ / R) := by
      refine (Complex.continuous_re.comp (at_cont i)).continuousAt.eventually_lt continuousAt_const ?_
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hi
      have n := Circle.normSq_coe (w i)
      rw [Complex.normSq_apply, hi.2, mul_zero, add_zero] at n
      have m : ((w i : Circle) : ℂ).re = -1 := by nlinarith [hi.1]
      show ((w i : Circle) : ℂ).re < _
      rw [m, ← Real.cos_pi]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl q
    have z : (fun v : I → Circle => f (unwind R v)) =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [far] with v hv
      refine out _ (lt_of_lt_of_le ?_ (norm_le_pi_norm (unwind R v) i))
      by_contra small
      refine absurd hv (not_lt.mpr ?_)
      rw [not_lt, Real.norm_eq_abs, unwind, abs_mul, abs_of_pos (by positivity : 0 < R / Real.pi), div_mul_eq_mul_div, div_le_iff₀ p] at small
      have c := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) q.le (show |Complex.arg (v i)| ≤ Real.pi * ρ / R by rw [le_div_iff₀ R0]; linarith)
      rwa [Real.cos_abs, Complex.cos_arg (Circle.coe_ne_zero _), Circle.norm_coe, div_one] at c
    exact continuousAt_const.congr z.symm

omit [Fintype I] in
theorem wave_circle (a : ℝ) : ((Circle.exp a : Circle) : ℂ) = Complex.exp (a * Complex.I) := Circle.coe_exp a

/-- **Sums of plane waves come close to every state** in a box of any size, and are nowhere much larger than it. -/
theorem near {R ρ : ℝ} (ρ0 : 0 ≤ ρ) (hR : ρ < R) {f : (I → ℝ) → ℂ} (cf : Continuous f) (out : ∀ x, ρ < ‖x‖ → f x = 0) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) {ε : ℝ} (e : 0 < ε) : ∃ p ∈ sums I, (∀ x, ‖x‖ < R → ‖p x - f x‖ ≤ ε) ∧ ∀ x, ‖p x‖ ≤ B + ε := by
  classical
  have R0 : 0 < R := ρ0.trans_lt hR
  let F : C(I → Circle, ℂ) := ⟨fun w => f (unwind R w), round ρ0 hR cf out⟩
  let c : I → C(I → Circle, ℂ) := fun i => ⟨fun w => ((w i : Circle) : ℂ), at_cont i⟩
  let A : StarSubalgebra ℂ C(I → Circle, ℂ) := StarAlgebra.adjoin ℂ (Set.range c)
  have full : A.topologicalClosure = ⊤ := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A fun x y ne => by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by by_contra h; push_neg at h; exact ne (funext h)
    exact ⟨_, ⟨c i, StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩, rfl⟩, fun h => hi (Subtype.ext h)⟩
  have one : ∀ (i : I) (x : I → ℝ), c i (wind R x) = plane (Pi.single i (Real.pi / R)) x := fun i x => by
    show ((Circle.exp (Real.pi * x i / R) : Circle) : ℂ) = Complex.exp _
    rw [wave_circle]
    congr 3
    rw [Finset.sum_eq_single i (fun j _ ne => by rw [Pi.single_eq_of_ne ne, zero_mul]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]; ring
  have pure : ∀ g ∈ Submonoid.closure (Set.range c ∪ star (Set.range c)), ∃ k : I → ℝ, ∀ x, g (wind R x) = plane k x := fun g hg => by
    induction hg using Submonoid.closure_induction with
    | mem g h =>
      rcases h with ⟨i, rfl⟩ | ⟨i, h⟩
      · exact ⟨_, one i⟩
      · refine ⟨-Pi.single i (Real.pi / R), fun x => ?_⟩
        have : g = star (c i) := by rw [h, star_star]
        rw [this]
        show conj (c i (wind R x)) = _
        rw [one]
        unfold plane
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
        push_cast; ring
    | one => exact ⟨0, fun x => by simp [plane]⟩
    | mul g h _ _ a b =>
      obtain ⟨k, hk⟩ := a
      obtain ⟨l, hl⟩ := b
      refine ⟨k + l, fun x => ?_⟩
      rw [ContinuousMap.mul_apply, hk, hl]
      unfold plane
      rw [← Complex.exp_add]
      congr 1
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      push_cast; ring
  have span : ∀ g ∈ Submodule.span ℂ (Submonoid.closure (Set.range c ∪ star (Set.range c)) : Set C(I → Circle, ℂ)), (fun x => g (wind R x)) ∈ sums I := fun g hg => by
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨k, hk⟩ := pure g h
      rw [funext hk]
      exact Submodule.subset_span ⟨k, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add g h _ _ a b => exact Submodule.add_mem _ a b
    | smul z g _ a => exact Submodule.smul_mem _ z a
  have mem : F ∈ closure (A : Set C(I → Circle, ℂ)) := by
    have : F ∈ A.topologicalClosure := by rw [full]; exact StarSubalgebra.mem_top
    exact this
  obtain ⟨g, hg, d⟩ := Metric.mem_closure_iff.mp mem ε e
  have le : ∀ w, ‖g w - F w‖ ≤ ε := fun w => by
    have := ContinuousMap.norm_coe_le_norm (g - F) w
    rw [← dist_eq_norm, dist_comm] at this
    exact this.trans d.le
  refine ⟨_, span g (by rw [← Algebra.adjoin_eq_span, ← StarAlgebra.adjoin_toSubalgebra]; exact hg), fun x hx => ?_, fun x => ?_⟩
  · have u := unwind_wind R0 (x := x) fun i => (norm_le_pi_norm x i).trans_lt hx
    have := le (wind R x)
    rwa [show F (wind R x) = f x from congrArg f u] at this
  · have := norm_le_norm_add_norm_sub' (g (wind R x)) (F (wind R x))
    linarith [le (wind R x), hB (unwind R (wind R x)), show ‖F (wind R x)‖ = ‖f (unwind R (wind R x))‖ from rfl]

/-- **What lies under a bell curve is not long**, however far it goes. -/
theorem tail (I : Type*) [Fintype I] : ∃ K, 0 ≤ K ∧ ∀ (f : State (volume : Measure (I → ℝ))) (C : ℝ), 0 ≤ C → (∀ x, ‖f x‖ ≤ C * Real.exp (-(‖x‖ ^ 2 / 16))) → ‖f‖ ≤ C * K := by
  let q := Real.exp (-(1 / 16))
  have q0 : 0 < q := Real.exp_pos _
  have q1 : q < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  let a : ℕ → ℝ := fun m => Real.exp (-((m : ℝ) ^ 2 / 16)) * (4 * ((m : ℝ) + 2)) ^ Fintype.card I
  have a0 : ∀ m, 0 ≤ a m := fun m => by positivity
  have sa : Summable a := by
    have s := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (Fintype.card I) (r := q) (by rwa [Real.norm_eq_abs, abs_of_pos q0])).comp_injective (add_left_injective 2)
    refine Summable.of_nonneg_of_le a0 (fun m => ?_) (s.mul_left (4 ^ Fintype.card I * (q ^ 2)⁻¹))
    show Real.exp (-((m : ℝ) ^ 2 / 16)) * (4 * ((m : ℝ) + 2)) ^ Fintype.card I ≤ 4 ^ Fintype.card I * (q ^ 2)⁻¹ * (((m + 2 : ℕ) : ℝ) ^ Fintype.card I * q ^ (m + 2))
    have e : Real.exp (-((m : ℝ) ^ 2 / 16)) ≤ q ^ m := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have : (m : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero m
      linarith
    calc _ ≤ q ^ m * (4 * ((m : ℝ) + 2)) ^ Fintype.card I := mul_le_mul_of_nonneg_right e (by positivity)
      _ = _ := by rw [mul_pow, pow_add]; push_cast; field_simp
  refine ⟨‖Tracks.flat (volume : Measure (I → ℝ)) 1‖ + ∑' m, a m, add_nonneg (norm_nonneg _) (tsum_nonneg a0), fun f C C0 h => ?_⟩
  let u : ℕ → State (volume : Measure (I → ℝ)) := fun m => mul (Tracks.flat (volume : Measure (I → ℝ)) m).2.1 f
  have ua : ∀ m x, u m x = ((max 0 (min 1 ((m : ℝ) + 1 - ‖x‖)) : ℝ) : ℂ) * f x := fun m x => rfl
  have first : ‖u 0‖ ≤ C * ‖Tracks.flat (volume : Measure (I → ℝ)) 1‖ := Tracks.small C0 (fun x => by
    rw [ua, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    have b := h x
    have c : Real.exp (-(‖x‖ ^ 2 / 16)) ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖x‖; linarith)
    calc _ ≤ 1 * (C * 1) := mul_le_mul (max_le zero_le_one (min_le_left _ _)) (b.trans (mul_le_mul_of_nonneg_left c C0)) (norm_nonneg _) zero_le_one
      _ = C := by ring) fun x hx => by
    rw [ua, max_eq_left ((min_le_right _ _).trans (by push_cast; linarith)), Complex.ofReal_zero, zero_mul]
  have step : ∀ m : ℕ, ‖u (m + 1) - u m‖ ≤ C * a m := fun m => by
    have s := Tracks.small (x := u (m + 1) - u m) (R := (m : ℝ) + 2) (c := C * Real.exp (-((m : ℝ) ^ 2 / 16))) (by positivity) (fun x => ?_) fun x hx => ?_
    · refine s.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Extent.flat_norm (by have := m.cast_nonneg (α := ℝ); linarith)) (Real.exp_pos _).le) C0
    · rw [sub_at, ua, ua, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      push_cast
      rcases le_or_gt ‖x‖ m with l | l
      · rw [min_eq_left (by linarith), min_eq_left (by linarith), sub_self, abs_zero, zero_mul]; positivity
      · have d : |max 0 (min 1 ((m : ℝ) + 1 + 1 - ‖x‖)) - max 0 (min 1 ((m : ℝ) + 1 - ‖x‖))| ≤ 1 := by
          have h₁ : max 0 (min 1 ((m : ℝ) + 1 + 1 - ‖x‖)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
          have h₂ : max 0 (min 1 ((m : ℝ) + 1 - ‖x‖)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
          rw [abs_le]; constructor <;> linarith [le_max_left 0 (min 1 ((m : ℝ) + 1 + 1 - ‖x‖)), le_max_left 0 (min 1 ((m : ℝ) + 1 - ‖x‖))]
        have e : Real.exp (-(‖x‖ ^ 2 / 16)) ≤ Real.exp (-((m : ℝ) ^ 2 / 16)) := Real.exp_le_exp.mpr (by
          have := pow_le_pow_left₀ (m.cast_nonneg (α := ℝ)) l.le 2
          linarith)
        calc _ ≤ 1 * (C * Real.exp (-(‖x‖ ^ 2 / 16))) := mul_le_mul d (h x) (norm_nonneg _) zero_le_one
          _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left e C0
    · rw [sub_at, ua, ua, max_eq_left ((min_le_right _ _).trans (by push_cast; linarith)), max_eq_left ((min_le_right _ _).trans (by linarith)), sub_self]
  have sum : ∀ M : ℕ, ‖u M‖ ≤ C * ‖Tracks.flat (volume : Measure (I → ℝ)) 1‖ + C * ∑ m ∈ Finset.range M, a m := fun M => by
    induction M with
    | zero => simpa using first
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add]
      have := norm_add_le (u M) (u (M + 1) - u M)
      rw [add_sub_cancel] at this
      linarith [step M]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, u M = f := by
    obtain ⟨R, hR⟩ := f.2.2.isBounded.subset_closedBall 0
    obtain ⟨M, hM⟩ := exists_nat_ge R
    refine ⟨M, Kasner.ext fun x => ?_⟩
    rw [ua]
    by_cases z : f x = 0
    · rw [z, mul_zero]
    · have := hR (subset_tsupport _ z)
      rw [mem_closedBall, dist_zero_right] at this
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, Complex.ofReal_one, one_mul]
  rw [← hM, mul_add]
  exact (sum M).trans (add_le_add_left (mul_le_mul_of_nonneg_left (sa.sum_le_tsum _ fun m _ => a0 m) C0) _)

theorem norm_sq_le (x : I → ℝ) : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
  have s0 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have : ‖x‖ ≤ √(∑ i, x i ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  calc ‖x‖ ^ 2 ≤ √(∑ i, x i ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := Real.sq_sqrt s0

/-- A function, cut off smoothly at the distance `n + 1`. -/
noncomputable def cut (n : ℕ) {g : (I → ℝ) → ℂ} (cg : Continuous g) : State (volume : Measure (I → ℝ)) :=
  ⟨fun x => Mass.table (((n : ℝ) + 1)⁻¹ • x) * g x, (Mass.table_smooth.continuous.comp (by fun_prop)).mul cg, HasCompactSupport.intro (isCompact_closedBall 0 ((n : ℝ) + 1)) fun x hx => by
    rw [mem_closedBall, dist_zero_right, not_le] at hx
    have n0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨i, hi⟩ : ∃ i, (n : ℝ) + 1 < ‖x i‖ := by
      by_contra h; push_neg at h
      exact absurd ((pi_norm_le_iff_of_nonneg n0.le).mpr h) (not_le.mpr hx)
    rw [Mass.table_zero (k := i) (by
      show 1 ≤ |((n : ℝ) + 1)⁻¹ * x i|
      rw [abs_mul, abs_of_pos (inv_pos.mpr n0), ← div_eq_inv_mul, le_div_iff₀ n0, one_mul]
      exact hi.le), zero_mul]⟩

theorem cut_at (n : ℕ) {g : (I → ℝ) → ℂ} (cg : Continuous g) (x : I → ℝ) : cut n cg x = Mass.table (((n : ℝ) + 1)⁻¹ • x) * g x := rfl

/-- The bell curve. -/
noncomputable def bell (x : I → ℝ) : ℂ := ((Real.exp (-(∑ i, x i ^ 2) / 4) : ℝ) : ℂ)

theorem bell_cont : Continuous (bell (I := I)) := by unfold bell; fun_prop

theorem plane_cont (k : I → ℝ) : Continuous (plane k) := by unfold plane; fun_prop

theorem sums_cont {p : (I → ℝ) → ℂ} (h : p ∈ sums I) : Continuous p := by
  induction h using Submodule.span_induction with
  | mem p h => obtain ⟨k, rfl⟩ := h; exact plane_cont k
  | zero => exact continuous_const
  | add p q _ _ a b => exact a.add b
  | smul z p _ a => exact continuous_const.mul a

theorem table_le (z : I → ℝ) : ‖Mass.table z‖ ≤ 1 := by
  unfold Mass.table
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => Mass.plateau_pos _)]
  refine Finset.prod_le_one (fun i _ => Mass.plateau_pos _) fun i _ => ?_
  have := Mass.plateau_anti (s := 0) (t := z i) (by rw [abs_zero]; exact abs_nonneg _)
  rwa [Mass.plateau_one (s := 0) (by norm_num)] at this

theorem table_one {z : I → ℝ} (h : ∀ i, |z i| ≤ 1 / 2) : Mass.table z = 1 := by
  unfold Mass.table
  rw [Finset.prod_eq_one fun i _ => Mass.plateau_one (h i), Complex.ofReal_one]

/-- **A map that is zero on plane waves under a bell curve is zero.** It is enough that it goes to zero when the waves are cut off later and later. -/
theorem kills {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] (A : State (volume : Measure (I → ℝ)) →ₗ[ℂ] N) {L : ℝ} (L0 : 0 ≤ L) (hA : ∀ f, ‖A f‖ ≤ L * ‖f‖)
    (h : ∀ k : I → ℝ, Tendsto (fun n => A (cut n ((plane_cont k).mul bell_cont))) atTop (𝓝 0)) (f : State (volume : Measure (I → ℝ))) : A f = 0 := by
  obtain ⟨K, K0, hK⟩ := tail I
  -- The same for finite sums.
  have fin : ∀ p (hp : p ∈ sums I), Tendsto (fun n => A (cut n ((sums_cont hp).mul bell_cont))) atTop (𝓝 0) := fun p hp => by
    induction hp using Submodule.span_induction with
    | mem p h' => obtain ⟨k, rfl⟩ := h'; exact h k
    | zero =>
      refine tendsto_const_nhds.congr fun n => ?_
      rw [show cut n _ = (0 : State (volume : Measure (I → ℝ))) from Kasner.ext fun x => by rw [cut_at]; show _ * (0 * _) = (0 : ℂ); ring, map_zero]
    | add p q hp hq a b =>
      have := a.add b
      rw [add_zero] at this
      refine this.congr fun n => ?_
      rw [← map_add]
      congr 1
      refine Kasner.ext fun x => ?_
      rw [add_at, cut_at, cut_at, cut_at]
      show _ * (p x * _) + _ * (q x * _) = _ * ((p x + q x) * _); ring
    | smul z p hp a =>
      have := a.const_smul z
      rw [smul_zero] at this
      refine this.congr fun n => ?_
      rw [← map_smul]
      congr 1
      refine Kasner.ext fun x => ?_
      rw [smul_at, cut_at, cut_at]
      show z * (_ * (p x * _)) = _ * ((z * p x) * _); ring
  obtain ⟨ρ, ρ0, out⟩ : ∃ ρ, 0 ≤ ρ ∧ ∀ x, ρ < ‖x‖ → f x = 0 := by
    obtain ⟨R, hR⟩ := f.2.2.isBounded.subset_closedBall 0
    refine ⟨max R 0, le_max_right _ _, fun x hx => by_contra fun q => ?_⟩
    have := hR (subset_tsupport _ q)
    rw [mem_closedBall, dist_zero_right] at this; linarith [le_max_left R 0]
  let φ : (I → ℝ) → ℂ := fun x => f x * ((Real.exp ((∑ i, x i ^ 2) / 4) : ℝ) : ℂ)
  have cφ : Continuous φ := f.2.1.mul (by fun_prop)
  have oφ : ∀ x, ρ < ‖x‖ → φ x = 0 := fun x hx => by show f x * _ = 0; rw [out x hx, zero_mul]
  have φb : ∀ x, φ x * bell x = f x := fun x => by
    show f x * _ * bell x = f x
    unfold bell
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show (∑ i, x i ^ 2) / 4 + -(∑ i, x i ^ 2) / 4 = 0 by ring, Real.exp_zero, Complex.ofReal_one, mul_one]
  have sφ : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall 0 ρ) fun x hx => oφ x (by rwa [mem_closedBall, dist_zero_right, not_le] at hx)
  obtain ⟨B, hB⟩ := cφ.bounded_above_of_compact_support sφ
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have bl : ∀ x : I → ℝ, ‖bell x‖ ≤ Real.exp (-(‖x‖ ^ 2 / 4)) := fun x => by
    unfold bell
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by have := norm_sq_le x; linarith)
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε ε0 => ?_)
  rw [zero_add]
  let δ := min 1 (ε / (2 * (L * K + 1)))
  have δ0 : 0 < δ := lt_min one_pos (by positivity)
  let R := max (ρ + 1) (8 * (B + 1) / δ)
  have R1 : 1 ≤ R := le_max_of_le_left (by linarith)
  have small : (B + 1) * Real.exp (-(R ^ 2 / 8)) ≤ δ := by
    have a : R / 8 ≤ Real.exp (R ^ 2 / 8) := by have := Real.add_one_le_exp (R ^ 2 / 8); nlinarith
    have b : 8 * (B + 1) ≤ δ * R := by
      have := le_max_right (ρ + 1) (8 * (B + 1) / δ)
      rw [div_le_iff₀ δ0] at this; linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left a δ0.le]
  obtain ⟨p, hp, close, le⟩ := near ρ0 (lt_of_lt_of_le (lt_add_one ρ) (le_max_left _ _) : ρ < R) cφ oφ hB δ0
  have ev : ∀ᶠ n : ℕ in atTop, ‖A f‖ ≤ L * (δ * K) + ‖A (cut n ((sums_cont hp).mul bell_cont))‖ := by
    obtain ⟨m, hm⟩ := exists_nat_ge (2 * R)
    filter_upwards [eventually_ge_atTop m] with n hn
    have hn' : 2 * R ≤ (n : ℝ) + 1 := by have : (m : ℝ) ≤ n := by exact_mod_cast hn
                                         linarith
    have n0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have d : ‖f - cut n ((sums_cont hp).mul bell_cont)‖ ≤ δ * K := hK _ δ δ0.le fun x => by
      rw [sub_at, cut_at]
      rcases lt_or_ge ‖x‖ R with l | l
      · rw [table_one fun i => ?_, one_mul, ← φb, ← sub_mul, norm_mul, norm_sub_rev]
        · refine mul_le_mul (close x l) ((bl x).trans (Real.exp_le_exp.mpr ?_)) (norm_nonneg _) δ0.le
          have := sq_nonneg ‖x‖; linarith
        · show |((n : ℝ) + 1)⁻¹ * x i| ≤ 1 / 2
          rw [abs_mul, abs_of_pos (inv_pos.mpr n0), ← div_eq_inv_mul, div_le_iff₀ n0]
          have := (norm_le_pi_norm x i).trans l.le
          rw [Real.norm_eq_abs] at this; linarith
      · rw [out x (lt_of_lt_of_le (lt_of_lt_of_le (lt_add_one ρ) (le_max_left _ _)) l), zero_sub, norm_neg, norm_mul, norm_mul]
        have e : Real.exp (-(‖x‖ ^ 2 / 4)) ≤ Real.exp (-(R ^ 2 / 8)) * Real.exp (-(‖x‖ ^ 2 / 16)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have := pow_le_pow_left₀ (by linarith) l 2
          have := sq_nonneg ‖x‖
          linarith
        calc _ ≤ 1 * ((B + 1) * Real.exp (-(‖x‖ ^ 2 / 4))) := mul_le_mul (table_le _) (mul_le_mul ((le x).trans (by linarith [min_le_left 1 (ε / (2 * (L * K + 1)))])) (bl x) (norm_nonneg _) (by linarith)) (by positivity) zero_le_one
          _ ≤ (B + 1) * Real.exp (-(R ^ 2 / 8)) * Real.exp (-(‖x‖ ^ 2 / 16)) := by rw [one_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left e (by linarith)
          _ ≤ _ := mul_le_mul_of_nonneg_right small (Real.exp_pos _).le
    have s := norm_add_le (A (f - cut n ((sums_cont hp).mul bell_cont))) (A (cut n ((sums_cont hp).mul bell_cont)))
    rw [← map_add, sub_add_cancel] at s
    have := (hA (f - cut n ((sums_cont hp).mul bell_cont))).trans (mul_le_mul_of_nonneg_left d L0)
    linarith
  have lim := (fin p hp).norm
  rw [norm_zero] at lim
  have := ge_of_tendsto (tendsto_const_nhds.add lim) ev
  rw [add_zero] at this
  refine this.trans ?_
  have : δ ≤ ε / (2 * (L * K + 1)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at this
  nlinarith [mul_nonneg L0 K0]

#print axioms near
#print axioms tail
#print axioms kills
end Spans
