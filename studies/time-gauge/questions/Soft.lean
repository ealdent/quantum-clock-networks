import Weights
import Even
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/- Smooth moments are enough, in a flat space with any number of dimensions. A moment may have sharp edges. It is shown that close above and close below it there are smooth moments. The smooth one comes from finitely many smooth cones over the moment. Their least value has edges, too, so a smooth replacement for the least value is taken, `- β * log (∑ exp (- f i / β))`. It is not steeper than the cones. -/
namespace Soft
open Set Filter Topology Weights
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A round cone with the slope `k`, whose tip is rounded off at the scale `ε`. -/
noncomputable def cone (k ε : ℝ) (y x : X) : ℝ := k * √(‖x - y‖ ^ 2 + ε ^ 2)

theorem cone_smooth {k ε : ℝ} (ε0 : 0 < ε) (y : X) : ContDiff ℝ ∞ (cone k ε y) :=
  contDiff_const.mul ((((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).sqrt fun x => by positivity)

omit [InnerProductSpace ℝ X] in
theorem cone_low {k ε : ℝ} (k0 : 0 ≤ k) (y x : X) : k * ‖x - y‖ ≤ cone k ε y x :=
  mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])) k0

omit [InnerProductSpace ℝ X] in
theorem cone_high {k ε : ℝ} (k0 : 0 ≤ k) (ε0 : 0 ≤ ε) (y x : X) : cone k ε y x ≤ k * (‖x - y‖ + ε) :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg (norm_nonneg (x - y)) ε0]⟩) k0

omit [InnerProductSpace ℝ X] in
theorem cone_slope {k ε : ℝ} (k0 : 0 ≤ k) (y x z : X) : cone k ε y x ≤ cone k ε y z + k * ‖x - z‖ := by
  unfold cone
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) k0
  have h₁ := Real.sq_sqrt (show 0 ≤ ‖z - y‖ ^ 2 + ε ^ 2 by positivity)
  have h₂ : ‖z - y‖ ≤ √(‖z - y‖ ^ 2 + ε ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
  have h₃ : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by have := norm_add_le (x - z) (z - y); rwa [sub_add_sub_cancel] at this
  have h₄ : ‖x - y‖ ^ 2 ≤ (‖x - z‖ + ‖z - y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h₃ 2
  nlinarith [mul_le_mul_of_nonneg_left h₂ (norm_nonneg (x - z))]

variable [FiniteDimensional ℝ X]

/-- **A function that is less steep than light has a smooth one near it in any bounded part of space, that is not steeper.** -/
theorem smoothen {C : X → ℝ} {k ρ δ : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 1) (lip : ∀ x y, C x - C y ≤ k * ‖x - y‖) (ρ0 : 0 ≤ ρ) (δ0 : 0 < δ) :
    ∃ G : X → ℝ, ContDiff ℝ ∞ G ∧ (∀ x y, G x - G y ≤ k * ‖x - y‖) ∧ ∀ x, ‖x‖ ≤ ρ → |G x - C x| ≤ δ := by
  classical
  obtain ⟨t, -, ft, ht⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : X) ρ) (show 0 < δ / 3 by linarith)
  lift t to Finset X using ft
  have ne : t.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.mp (ht (mem_closedBall_zero_iff.mpr (by rwa [norm_zero]) : (0 : X) ∈ Metric.closedBall 0 ρ))
    exact ⟨y, hy⟩
  have n1 : (1 : ℝ) ≤ t.card := by exact_mod_cast ne.card_pos
  have l0 : 0 ≤ Real.log t.card := Real.log_nonneg n1
  set β := δ / (Real.log t.card + 1) with hβ
  have β0 : 0 < β := by positivity
  have βl : β * Real.log t.card ≤ δ := by
    rw [hβ, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  let f : X → X → ℝ := fun y x => C y + cone k (δ / 3) y x
  let Z : X → ℝ := fun x => ∑ y ∈ t, Real.exp (-(f y x / β))
  have Z0 : ∀ x, 0 < Z x := fun x => Finset.sum_pos (fun _ _ => Real.exp_pos _) ne
  have sZ : ContDiff ℝ ∞ Z := ContDiff.sum fun y _ => ((contDiff_const.add (cone_smooth (by linarith) y)).div_const β).neg.exp
  refine ⟨fun x => -(β * Real.log (Z x)), (contDiff_const.mul (sZ.log fun x => (Z0 x).ne')).neg, fun x y => ?_, fun x hx => ?_⟩
  · have h : Real.exp (-(k * ‖x - y‖ / β)) * Z y ≤ Z x := by
      show _ * ∑ z ∈ t, _ ≤ ∑ z ∈ t, _
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [← neg_add, neg_le_neg_iff, ← add_div]
      refine div_le_div_of_nonneg_right ?_ β0.le
      show C z + cone k (δ / 3) z x ≤ k * ‖x - y‖ + (C z + cone k (δ / 3) z y)
      linarith [cone_slope (ε := δ / 3) k0 z x y]
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) (Z0 y)) h
    rw [Real.log_mul (Real.exp_pos _).ne' (Z0 y).ne', Real.log_exp] at h
    have := mul_le_mul_of_nonneg_left h β0.le
    rw [mul_add, mul_neg, mul_div_cancel₀ _ β0.ne'] at this
    show -(β * Real.log (Z x)) - -(β * Real.log (Z y)) ≤ _
    linarith
  · rw [abs_le]
    constructor
    · have h : Z x ≤ t.card * Real.exp (-(C x / β)) := by
        rw [← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun z _ => Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ?_ β0.le))
        show C x ≤ C z + cone k (δ / 3) z x
        linarith [lip x z, cone_low (ε := δ / 3) k0 z x]
      have h := Real.log_le_log (Z0 x) h
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h
      have := mul_le_mul_of_nonneg_left h β0.le
      rw [mul_add, mul_neg, mul_div_cancel₀ _ β0.ne'] at this
      show -δ ≤ -(β * Real.log (Z x)) - C x
      linarith
    · obtain ⟨z, hz, near⟩ := mem_iUnion₂.mp (ht (mem_closedBall_zero_iff.mpr hx))
      have near : ‖x - z‖ < δ / 3 := by rw [← dist_eq_norm]; exact near
      have h : Real.exp (-(f z x / β)) ≤ Z x := Finset.single_le_sum (f := fun y => Real.exp (-(f y x / β))) (fun _ _ => (Real.exp_pos _).le) hz
      have h := Real.log_le_log (Real.exp_pos _) h
      rw [Real.log_exp] at h
      have := mul_le_mul_of_nonneg_left h β0.le
      rw [mul_neg, mul_div_cancel₀ _ β0.ne'] at this
      have h₁ : f z x ≤ C z + k * (‖x - z‖ + δ / 3) := add_le_add_left (cone_high k0 (by linarith) z x) _
      have h₂ := lip z x
      rw [norm_sub_rev] at h₂
      have h₃ : k * ‖x - z‖ ≤ ‖x - z‖ := mul_le_of_le_one_left (norm_nonneg _) k1
      have h₄ : k * (δ / 3) ≤ δ / 3 := mul_le_of_le_one_left (by linarith) k1
      show -(β * Real.log (Z x)) - C x ≤ δ
      linarith

/-- One in the ball with the radius `L`, zero far away. -/
noncomputable def disc (L : ℝ) (x : X) : ℝ := plat (-(L ^ 2)) (L ^ 2) 1 (‖x‖ ^ 2)

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem disc_nonneg {L : ℝ} {x : X} : 0 ≤ disc L x := plat_nonneg

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem disc_le_one {L : ℝ} {x : X} : disc L x ≤ 1 := plat_le_one

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem disc_one {L : ℝ} {x : X} (h : ‖x‖ ≤ L) : disc L x = 1 :=
  plat_one one_pos (by nlinarith [sq_nonneg ‖x‖, sq_nonneg L]) (by nlinarith [norm_nonneg x])

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem disc_zero {L : ℝ} (L0 : 0 ≤ L) {x : X} (h : L + 1 ≤ ‖x‖) : disc L x = 0 :=
  plat_right one_pos (by nlinarith [norm_nonneg x])

omit [FiniteDimensional ℝ X] in
theorem disc_smooth (L : ℝ) : ContDiff ℝ ∞ (disc L : X → ℝ) := plat_smooth.comp (contDiff_id.norm_sq ℝ)

/-- The edge of the disc is not steeper than some `D`. -/
theorem disc_slope {L : ℝ} (L0 : 0 ≤ L) : ∃ D, 0 ≤ D ∧ ∀ x : X, ‖fderiv ℝ (disc L) x‖ ≤ D := by
  have c : HasCompactSupport (disc L : X → ℝ) := HasCompactSupport.intro (isCompact_closedBall (0 : X) (L + 1)) fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact disc_zero L0 hx.le
  obtain ⟨D, hD⟩ := (c.fderiv (𝕜 := ℝ)).exists_bound_of_continuous ((disc_smooth L).continuous_fderiv (by simp))
  exact ⟨D, (norm_nonneg _).trans (hD 0), hD⟩

variable {I : Set ℝ} {o : ℝ}

/-- Beside every moment there is a smooth one, moved by a small amount to the later side (`e = 1`) or to the earlier side (`e = -1`). -/
theorem beside (oI : IsOpen I) (ho : o ∈ I) (U : Even.Cut I o X) {δ e : ℝ} (δ0 : 0 < δ) (he : |e| ≤ 1) : ∃ T : Even.Cut I o X, ContDiff ℝ ∞ T.1 ∧ ∃ r, 0 < r ∧ 2 * r ≤ δ ∧ ∀ x, ∃ b, 0 ≤ b ∧ b ≤ 1 ∧ |T.1 x - U.1 x - e * r * b| ≤ r * b := by
  obtain ⟨inI, ⟨k, k0, k1, sl⟩, K, cK, hK⟩ := U.2
  have lip : ∀ x y, U.1 x - U.1 y ≤ k * ‖x - y‖ := fun x y => by have := sl x y; rwa [dist_eq_norm] at this
  obtain ⟨ρ, hρ⟩ := cK.isBounded.subset_closedBall 0
  have z : ∀ x, |ρ| + 1 ≤ ‖x‖ → U.1 x = o := fun x hx => hK x fun h => by
    have := hρ h
    rw [mem_closedBall_zero_iff] at this
    linarith [le_abs_self ρ]
  generalize hL : |ρ| + 1 = L at z
  have L0 : 0 ≤ L := by rw [← hL]; positivity
  -- All times near those of the moment belong to events.
  obtain ⟨ζ, ζ0, room⟩ : ∃ ζ, 0 < ζ ∧ ∀ x t, |t - U.1 x| ≤ ζ → t ∈ I := by
    have cR : IsCompact (insert o (U.1 '' K)) := (cK.image U.cont).insert o
    obtain ⟨ζ, ζ0, h⟩ := cR.exists_cthickening_subset_open oI (insert_subset ho (image_subset_iff.mpr fun x _ => inI x))
    refine ⟨ζ, ζ0, fun x t ht => h (Metric.mem_cthickening_of_dist_le t (U.1 x) ζ _ ?_ (by rwa [Real.dist_eq]))⟩
    by_cases hx : x ∈ K
    · exact Or.inr ⟨x, hx, rfl⟩
    · exact Or.inl (hK x hx)
  obtain ⟨D, D0, hD⟩ := disc_slope (X := X) L0
  obtain ⟨D', D0', hD'⟩ := disc_slope (X := X) (show 0 ≤ L + 1 by linarith)
  obtain ⟨r, r0, r₁, r₂, r₃⟩ : ∃ r, 0 < r ∧ 2 * r ≤ δ ∧ 2 * r ≤ ζ ∧ r * (D + D') ≤ (1 - k) / 2 := by
    have p : 0 < (1 - k) / 2 / (D + D' + 1) := div_pos (by linarith) (by linarith)
    have p' : 0 < min (min (δ / 2) (ζ / 2)) ((1 - k) / 2 / (D + D' + 1)) := lt_min (lt_min (by linarith) (by linarith)) p
    refine ⟨min (min (δ / 2) (ζ / 2)) ((1 - k) / 2 / (D + D' + 1)), p', ?_, ?_, ?_⟩
    · linarith [(min_le_left (min (δ / 2) (ζ / 2)) ((1 - k) / 2 / (D + D' + 1))).trans (min_le_left _ _)]
    · linarith [(min_le_left (min (δ / 2) (ζ / 2)) ((1 - k) / 2 / (D + D' + 1))).trans (min_le_right _ _)]
    · have := min_le_right (min (δ / 2) (ζ / 2)) ((1 - k) / 2 / (D + D' + 1))
      rw [le_div_iff₀ (by linarith)] at this
      linarith
  obtain ⟨G, sG, stG, near⟩ := smoothen k0 k1.le lip (show 0 ≤ L + 1 by linarith) r0
  let T : X → ℝ := fun x => o + disc L x * (G x - o) + e * r * disc (L + 1) x
  have sT : ContDiff ℝ ∞ T := (contDiff_const.add ((disc_smooth L).mul (sG.sub contDiff_const))).add (contDiff_const.mul (disc_smooth (L + 1)))
  have dG : ∀ x, ‖fderiv ℝ G x‖ ≤ k := fun x => norm_fderiv_le_of_lip' ℝ k0 (Eventually.of_forall fun y => by
    have h₁ := stG y x
    have h₂ := stG x y
    rw [norm_sub_rev] at h₂
    exact abs_le.mpr ⟨by linarith, h₁⟩)
  have steep : ∀ x, ‖fderiv ℝ T x‖ ≤ (1 + k) / 2 := fun x => by
    have d₁ := ((disc_smooth (X := X) L).differentiable (by simp) x).hasFDerivAt
    have d₂ := ((disc_smooth (X := X) (L + 1)).differentiable (by simp) x).hasFDerivAt
    have d₃ := (sG.differentiable (by simp) x).hasFDerivAt
    have d := ((d₁.mul (d₃.sub_const o)).const_add o).add (d₂.const_mul (e * r))
    have d : fderiv ℝ T x = disc L x • fderiv ℝ G x + (G x - o) • fderiv ℝ (disc L) x + (e * r) • fderiv ℝ (disc (L + 1)) x := d.fderiv
    have a₁ : ‖disc L x • fderiv ℝ G x‖ ≤ k := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg disc_nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) disc_le_one).trans (dG x)
    have a₂ : ‖(G x - o) • fderiv ℝ (disc L) x‖ ≤ r * D := by
      rw [norm_smul, Real.norm_eq_abs]
      by_cases h₁ : ‖x‖ < L
      · have flat : (disc L : X → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h₁)] with y hy
          exact disc_one (le_of_lt hy)
        rw [flat.fderiv_eq, fderiv_fun_const]
        simp only [Pi.zero_apply, norm_zero, mul_zero]
        positivity
      by_cases h₂ : L + 1 < ‖x‖
      · have flat : (disc L : X → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h₂)] with y hy
          exact disc_zero L0 (le_of_lt hy)
        rw [flat.fderiv_eq, fderiv_fun_const]
        simp only [Pi.zero_apply, norm_zero, mul_zero]
        positivity
      push_neg at h₁ h₂
      refine mul_le_mul ?_ (hD x) (norm_nonneg _) r0.le
      rw [← z x h₁]
      exact near x h₂
    have a₃ : ‖(e * r) • fderiv ℝ (disc (L + 1)) x‖ ≤ r * D' := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos r0]
      exact mul_le_mul (mul_le_of_le_one_left r0.le he) (hD' x) (norm_nonneg _) r0.le
    rw [d]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add a₁ a₂)) a₃).trans ?_)
    linarith
  have far : ∀ x, ∃ b, 0 ≤ b ∧ b ≤ 1 ∧ |T x - U.1 x - e * r * b| ≤ r * b := fun x => by
    refine ⟨disc (L + 1) x, disc_nonneg, disc_le_one, ?_⟩
    have same : T x - U.1 x - e * r * disc (L + 1) x = o + disc L x * (G x - o) - U.1 x := by show o + _ + _ - _ - _ = _; ring
    rw [same]
    by_cases h₁ : ‖x‖ ≤ L
    · rw [disc_one h₁, disc_one (h₁.trans (by linarith)), one_mul, mul_one, add_sub_cancel]
      exact near x (h₁.trans (by linarith))
    push_neg at h₁
    have out := z x h₁.le
    by_cases h₂ : ‖x‖ ≤ L + 1
    · rw [disc_one h₂, mul_one, out, add_sub_cancel_left, abs_mul, abs_of_nonneg disc_nonneg, ← out]
      exact (mul_le_of_le_one_left (abs_nonneg _) disc_le_one).trans (near x h₂)
    · push_neg at h₂
      rw [disc_zero L0 h₂.le, zero_mul, add_zero, out, sub_self, abs_zero]
      exact mul_nonneg r0.le disc_nonneg
  have inside : ∀ x, T x ∈ I := fun x => by
    obtain ⟨b, b0, b1, hb⟩ := far x
    refine room x _ ?_
    have h₁ := abs_add_le (T x - U.1 x - e * r * b) (e * r * b)
    rw [sub_add_cancel, abs_mul (e * r), abs_mul e, abs_of_pos r0, abs_of_nonneg b0] at h₁
    have h₂ : |e| * r * b ≤ r := (mul_le_of_le_one_right (by positivity) b1).trans (mul_le_of_le_one_left r0.le he)
    have h₃ : r * b ≤ r := mul_le_of_le_one_right r0.le b1
    linarith
  refine ⟨⟨T, inside, ⟨(1 + k) / 2, by linarith, by linarith, fun x y => ?_⟩, Metric.closedBall 0 (L + 2), isCompact_closedBall _ _, fun x hx => ?_⟩, sT, r, r0, r₁, far⟩
  · have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := T) (C := (1 + k) / 2) (x := y) (y := x) (fun x _ => sT.differentiable (by simp) x) (fun x _ => steep x) trivial trivial
    rw [dist_eq_norm]
    exact (le_abs_self _).trans this
  · rw [mem_closedBall_zero_iff, not_le] at hx
    show o + disc L x * (G x - o) + e * r * disc (L + 1) x = o
    rw [disc_zero L0 (by linarith), disc_zero (by linarith) (by linarith), zero_mul, mul_zero, add_zero, add_zero]

/-- **Smooth moments come close to all moments, from the later side and from the earlier side**, with any number of dimensions of space, and also if the time has a beginning or an end. -/
theorem fine (oI : IsOpen I) (ho : o ∈ I) : Even.Fine fun T : {T : Even.Cut I o X // ContDiff ℝ ∞ T.1} => T.1 where
  above := fun U δ δ0 => by
    obtain ⟨T, sT, r, r0, r₁, h⟩ := beside oI ho U (e := 1) δ0 (by rw [abs_one])
    refine ⟨⟨T, sT⟩, fun x => ?_⟩
    obtain ⟨b, b0, b1, hb⟩ := h x
    have := abs_le.mp hb
    have : r * b ≤ r := mul_le_of_le_one_right r0.le b1
    constructor <;> linarith
  below := fun U δ δ0 => by
    obtain ⟨T, sT, r, r0, r₁, h⟩ := beside oI ho U (e := -1) δ0 (by rw [abs_neg, abs_one])
    refine ⟨⟨T, sT⟩, fun x => ?_⟩
    obtain ⟨b, b0, b1, hb⟩ := h x
    have := abs_le.mp hb
    have : r * b ≤ r := mul_le_of_le_one_right r0.le b1
    constructor <;> linarith

/-- At every place there are two smooth moments, one after the other, with any two times. -/
theorem two (cI : I.OrdConnected) (ho : o ∈ I) (x : X) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) (l : t ≤ s) : ∃ r u : {T : Even.Cut I o X // ContDiff ℝ ∞ T.1}, r.1.1 x = t ∧ u.1.1 x = s ∧ ∀ y, r.1.1 y ≤ u.1.1 y := by
  obtain ⟨D, D0, hD⟩ := disc_slope (X := X) zero_le_one
  set ρ := 2 * (|t - o| + |s - o|) * D + 1 with hρ
  have ρ0 : 0 < ρ := by positivity
  let φ : X → ℝ := fun z => disc 1 (ρ⁻¹ • (z - x))
  have sφ : ContDiff ℝ ∞ φ := (disc_smooth 1).comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have lip : ∀ z y, |φ z - φ y| ≤ D * ρ⁻¹ * ‖z - y‖ := fun z y => by
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := (disc 1 : X → ℝ)) (C := D) (x := ρ⁻¹ • (y - x)) (y := ρ⁻¹ • (z - x)) (fun x _ => (disc_smooth 1).differentiable (by simp) x) (fun x _ => hD x) trivial trivial
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs ρ⁻¹, abs_of_pos (inv_pos.mpr ρ0), ← mul_assoc] at this
    exact this
  have make : ∀ q ∈ I, |q - o| ≤ |t - o| + |s - o| → ∃ r : {T : Even.Cut I o X // ContDiff ℝ ∞ T.1}, ∀ z, r.1.1 z = o + (q - o) * φ z := fun q hq big => by
    refine ⟨⟨⟨fun z => o + (q - o) * φ z, fun z => ?_, ⟨1 / 2, by norm_num, by norm_num, fun z y => ?_⟩, Metric.closedBall x (2 * ρ), isCompact_closedBall _ _, fun z hz => ?_⟩, contDiff_const.add (contDiff_const.mul sφ)⟩, fun _ => rfl⟩
    · have h₀ : 0 ≤ φ z := disc_nonneg
      have h₁ : φ z ≤ 1 := disc_le_one
      refine cI.uIcc_subset ho hq ?_
      rcases le_total o q with h | h
      · rw [uIcc_of_le h]; constructor <;> nlinarith
      · rw [uIcc_of_ge h]; constructor <;> nlinarith
    · show o + (q - o) * φ z - (o + (q - o) * φ y) ≤ 1 / 2 * dist z y
      have e : o + (q - o) * φ z - (o + (q - o) * φ y) = (q - o) * (φ z - φ y) := by ring
      rw [e, dist_eq_norm]
      calc _ ≤ |q - o| * |φ z - φ y| := (le_abs_self _).trans (abs_mul _ _).le
        _ ≤ (|t - o| + |s - o|) * (D * ρ⁻¹ * ‖z - y‖) := mul_le_mul big (lip z y) (abs_nonneg _) (by positivity)
        _ = (|t - o| + |s - o|) * D * ρ⁻¹ * ‖z - y‖ := by ring
        _ ≤ 1 / 2 * ‖z - y‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [← div_eq_mul_inv, div_le_iff₀ ρ0]
          linarith
    · rw [Metric.mem_closedBall, not_le, dist_eq_norm] at hz
      show o + (q - o) * disc 1 (ρ⁻¹ • (z - x)) = o
      rw [disc_zero zero_le_one, mul_zero, add_zero]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ρ0), ← div_eq_inv_mul, le_div_iff₀ ρ0]
      linarith
  obtain ⟨r, hr⟩ := make t ht (by linarith [abs_nonneg (s - o)])
  obtain ⟨u, hu⟩ := make s hs (by linarith [abs_nonneg (t - o)])
  have one : φ x = 1 := by
    show disc 1 (ρ⁻¹ • (x - x)) = 1
    rw [sub_self, smul_zero]
    exact disc_one (by rw [norm_zero]; exact zero_le_one)
  refine ⟨r, u, by rw [hr, one]; ring, by rw [hu, one]; ring, fun y => ?_⟩
  rw [hr, hu]
  have : 0 ≤ φ y := disc_nonneg
  nlinarith

#print axioms smoothen
#print axioms fine
#print axioms two
end Soft
