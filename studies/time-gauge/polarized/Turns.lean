import Swell

/- **A large-scale state with both polarizations.** Rows of turning waves with slightly different numbers of waves are added up. In the sum all four operators that take waves away act as fixed numbers when the scale goes to infinity. -/
namespace Turns
open Swaps Mirror Weave Entries Reorder Relations Conjugate Shift Circular Evenly Glide Evolve Words Spin Pulled Held Roots Swell Firm
open Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

variable {α ν : ℝ}

/-- The smallest number of waves, less one. -/
noncomputable def least (ν c : ℝ) : ℕ := ⌊ν * c⌋₊

/-- How many different numbers of waves there are. -/
noncomputable def width (c : ℝ) : ℕ := ⌈√c⌉₊

/-- One row at the damping `κ`, divided by the length that it has without damping. -/
noncomputable def term (α ν c κ : ℝ) (j : ℕ) : Waves := ((‖turning (base (c * α)) (least ν c + j)‖⁻¹ : ℝ) : ℂ) • turning (base (c * α + κ)) (least ν c + j)

/-- **The state.** -/
noncomputable def turned (α ν c κ : ℝ) : Waves := ∑ j ∈ Finset.range (width c), term α ν c κ (j + 1)

/-- The largest allowed ratio of the number of waves and their distance. -/
noncomputable def ratio (α ν : ℝ) : ℝ := 2 * ν / α + 1

theorem ratio_pos (α0 : 0 < α) (ν0 : 0 ≤ ν) : 0 ≤ ratio α ν := by rw [ratio]; positivity

theorem sqrt_large : Tendsto Real.sqrt atTop atTop := tendsto_atTop.mpr fun b => by
  filter_upwards [eventually_ge_atTop (b ^ 2)] with c hc
  exact Real.le_sqrt_of_sq_le hc

theorem width_large : Tendsto (fun c => (width c : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun c => Nat.le_ceil (√c)) sqrt_large

theorem width_small : Tendsto (fun c => (width c : ℝ) / c) atTop (𝓝 0) := by
  have h : Tendsto (fun c : ℝ => (√c)⁻¹ + c⁻¹) atTop (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.comp sqrt_large).add tendsto_inv_atTop_zero
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop 0] with c c0
    positivity
  · filter_upwards [eventually_gt_atTop 0] with c c0
    have := (Nat.ceil_lt_add_one (Real.sqrt_nonneg c)).le
    have s := Real.sqrt_pos.mpr c0
    have e : (√c)⁻¹ + c⁻¹ = (√c + 1) / c := by
      have q := Real.mul_self_sqrt c0.le
      field_simp
      nlinarith
    rw [e]
    exact div_le_div_of_nonneg_right this c0.le

/-- The numbers of waves are allowed ones. -/
theorem fits (α0 : 0 < α) (ν0 : 0 ≤ ν) (κ G : ℝ) : ∀ᶠ c in atTop, G ≤ c * α + κ ∧ ∀ j ≤ width c, ((least ν c + j : ℕ) : ℝ) ≤ ratio α ν * (c * α + κ) := by
  have R0 := ratio_pos α0 ν0
  filter_upwards [eventually_ge_atTop ((G - κ) / α), eventually_ge_atTop ((2 / α) ^ 2), eventually_ge_atTop (2 * (1 - ratio α ν * κ) / α), eventually_gt_atTop 0] with c h1 h2 h3 c0
  rw [div_le_iff₀ α0] at h1 h3
  refine ⟨by linarith, fun j hj => ?_⟩
  have a : ((least ν c : ℕ) : ℝ) ≤ ν * c := Nat.floor_le (by positivity)
  have b : ((width c : ℕ) : ℝ) ≤ √c + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg c)).le
  have j' : (j : ℝ) ≤ width c := by exact_mod_cast hj
  have s : 2 / α ≤ √c := Real.le_sqrt_of_sq_le h2
  have s' : √c ≤ c * α / 2 := by
    rw [div_le_iff₀ α0] at s
    have q := Real.mul_self_sqrt c0.le
    nlinarith [Real.sqrt_nonneg c]
  have e : ratio α ν * (c * α + κ) = 2 * ν * c + c * α + ratio α ν * κ := by rw [ratio]; field_simp
  rw [e]
  push_cast
  have : 0 ≤ ν * c := by positivity
  linarith

theorem term_band (c κ : ℝ) (j : ℕ) : term α ν c κ j ∈ band ((least ν c : ℤ) + j) ((least ν c : ℤ) + j) := by
  have := turning_band (base (c * α + κ)) (least ν c + j)
  push_cast at this
  exact Submodule.smul_mem _ _ this

theorem term_norm (c κ : ℝ) (j : ℕ) : ‖term α ν c κ j‖ = ‖turning (base (c * α)) (least ν c + j)‖⁻¹ * ‖turning (base (c * α + κ)) (least ν c + j)‖ := by
  rw [term, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]

/-- The lengths of the single rows stay between two fixed numbers. -/
theorem term_between (α0 : 0 < α) (ν0 : 0 ≤ ν) (κ : ℝ) : ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ c in atTop, ∀ j ≤ width c, ‖term α ν c κ j‖ ≤ L ∧ L⁻¹ ≤ ‖term α ν c κ j‖ := by
  have R0 := ratio_pos α0 ν0
  set R := ratio α ν with hR
  refine ⟨Real.exp (|κ| * (R + 1) * R), Real.one_le_exp (by positivity), ?_⟩
  have E1 : 1 ≤ Real.exp (|κ| * (R + 1) * R) := Real.one_le_exp (by positivity)
  filter_upwards [fits α0 ν0 κ 1, fits α0 ν0 0 1] with c ⟨h1, h2⟩ ⟨h3, h4⟩ j hj
  rw [add_zero] at h3 h4
  have p0 := row_pos (A := c * α) (by linarith) (least ν c + j)
  have p1 := row_pos (A := c * α + κ) (by linarith) (least ν c + j)
  rw [term_norm]
  rcases le_total 0 κ with k | k
  · have s : ‖turning (base (c * α + κ)) (least ν c + j)‖ ≤ ‖turning (base (c * α)) (least ν c + j)‖ := by
      rw [← slide_base (by linarith) k]; exact Cluster.slide_short _ _
    have t := shift_norm h3 k R0 _ (h4 j hj)
    rw [abs_of_nonneg k]
    rw [abs_of_nonneg k] at E1
    constructor
    · rw [inv_mul_le_iff₀ p0]
      nlinarith
    · rw [inv_le_iff_one_le_mul₀ (by positivity), mul_assoc, ← div_eq_inv_mul, le_div_iff₀ p0, one_mul]
      linarith
  · have s : ‖turning (base (c * α)) (least ν c + j)‖ ≤ ‖turning (base (c * α + κ)) (least ν c + j)‖ := by
      rw [show c * α = c * α + κ + -κ by ring, ← slide_base (by linarith) (neg_nonneg.mpr k)]
      simp only [add_neg_cancel_right]
      exact Cluster.slide_short _ _
    have t := shift_norm h1 (neg_nonneg.mpr k) R0 _ (h2 j hj)
    rw [add_neg_cancel_right] at t
    rw [abs_of_nonpos k]
    rw [abs_of_nonpos k] at E1
    constructor
    · rw [inv_mul_le_iff₀ p0]
      linarith
    · refine (inv_le_one_of_one_le₀ E1).trans ?_
      rw [← div_eq_inv_mul, le_div_iff₀ p0, one_mul]
      exact s

/-- **The length of a sum of rows** on which operators have acted. -/
theorem sum_le {v : ℕ → Waves} {M n m : ℕ} {X : ℝ} (X0 : 0 ≤ X) (hv : ∀ j : ℕ, v j ∈ band ((M : ℤ) + j - n) ((M : ℤ) + j + n)) (h : ∀ j < m, ‖v j‖ ≤ X) : ‖∑ j ∈ Finset.range m, v j‖ ≤ (4 * n + 1) * X * √m := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  refine (sum_bound hv m).trans ?_
  have s : ∑ j ∈ Finset.range m, ‖v j‖ ^ 2 ≤ m * X ^ 2 := by
    refine (Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) (h j (Finset.mem_range.mp hj)) 2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), mul_pow]
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc _ ≤ (4 * (n : ℝ) + 1) * (m * X ^ 2) := mul_le_mul_of_nonneg_left s (by positivity)
    _ ≤ (4 * (n : ℝ) + 1) ^ 2 * (m * X ^ 2) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

theorem turned_size (α0 : 0 < α) (ν0 : 0 ≤ ν) : ∀ᶠ c in atTop, size (turned α ν) c = √(width c) := by
  filter_upwards [fits α0 ν0 0 1] with c ⟨h3, _⟩
  rw [add_zero] at h3
  have one : ∀ j, ‖term α ν c 0 j‖ = 1 := fun j => by
    rw [term_norm, add_zero]
    exact inv_mul_cancel₀ (row_pos (by linarith) _).ne'
  have := sum_exact (v := fun j => term α ν c 0 (j + 1)) (M := least ν c + 1) (fun j => by
    have := term_band (α := α) (ν := ν) c 0 (j + 1)
    push_cast at this ⊢
    rwa [show ((least ν c : ℤ) + 1 + j) = least ν c + (j + 1) by ring]) (width c)
  simp only [one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
  rw [size, turned, ← this, Real.sqrt_sq (norm_nonneg _)]

theorem turned_slid (α0 : 0 < α) (ν0 : 0 ≤ ν) (κ : ℝ) {k : ℝ} (hk : 0 ≤ k) : ∀ᶠ c in atTop, slide (ahead k hk) (turned α ν c κ) = turned α ν c (κ + k) := by
  filter_upwards [fits α0 ν0 κ 1] with c ⟨h, _⟩
  rw [turned, map_sum, turned]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [term, map_smul, slide_base (by linarith) hk, term, add_assoc]

theorem turned_lasts (α0 : 0 < α) (ν0 : 0 ≤ ν) (κ : ℝ) : size (turned α ν) =O[atTop] fun c => turned α ν c κ := by
  obtain ⟨L, L1, h⟩ := term_between α0 ν0 κ
  refine IsBigO.of_bound L ?_
  filter_upwards [h, turned_size α0 ν0] with c hc hs
  have e := sum_exact (v := fun j => term α ν c κ (j + 1)) (M := least ν c + 1) (fun j => by
    have := term_band (α := α) (ν := ν) c κ (j + 1)
    push_cast at this ⊢
    rwa [show ((least ν c : ℤ) + 1 + j) = least ν c + (j + 1) by ring]) (width c)
  have L0 : 0 < L := by linarith
  have low : (width c : ℝ) * (L⁻¹) ^ 2 ≤ ‖turned α ν c κ‖ ^ 2 := by
    rw [turned, e]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (by positivity) (hc (j + 1) (by have := Finset.mem_range.mp hj; omega)).2 2)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow]
  calc (width c : ℝ) = L ^ 2 * (width c * (L⁻¹) ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)

theorem takes_sum (ℓ : List Letter) (m : ℕ) (v : ℕ → Waves) : takes ℓ (∑ j ∈ Finset.range m, v j) = ∑ j ∈ Finset.range m, takes ℓ (v j) := map_sum (taker ℓ) _ _

/-- **All words of operators are bounded on the state.** -/
theorem turned_tame (α0 : 0 < α) (ν0 : 0 ≤ ν) (κ : ℝ) : Tame (size (turned α ν)) fun c => turned α ν c κ := fun ℓ _ => by
  obtain ⟨K, G, K1, G4, h⟩ := held (ratio_pos α0 ν0) ℓ.length
  obtain ⟨L, L1, hL⟩ := term_between α0 ν0 (κ - 1)
  refine IsBigO.of_bound ((4 * ℓ.length + 1) * (K * L)) ?_
  filter_upwards [fits α0 ν0 (κ - 1) G, hL, turned_size α0 ν0, turned_slid α0 ν0 (κ - 1) zero_le_one] with c ⟨h1, h2⟩ h3 h4 h5
  rw [sub_add_cancel] at h5
  rw [← h5, takes_slide, h4, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (Cluster.slide_short _ _).trans ?_
  set ℓ' : List Letter := (now ℓ c).map fun x => (x.1, shifted (ahead 1 zero_le_one) x.2) with hℓ
  have len : ℓ'.length = ℓ.length := by simp [hℓ, now]
  have right : ∀ x ∈ ℓ', 1 ≤ x.2.1.re := fun x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    show 1 ≤ (y.2.1 + ((1 : ℝ) : ℂ)).re
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [y.2.2]
  rw [turned, takes_sum]
  refine sum_le (M := least ν c + 1) (n := ℓ.length) (by positivity) (fun j => ?_) fun j hj => ?_
  · have := takes_band (term_band (α := α) (ν := ν) c (κ - 1) (j + 1)) ℓ'
    rw [len] at this
    push_cast at this ⊢
    rwa [show ((least ν c : ℤ) + 1 + j) = least ν c + (j + 1) by ring]
  · have a1 : (base (c * α + (κ - 1))).1.re = c * α + (κ - 1) := base_re (by linarith)
    have w := h (base (c * α + (κ - 1))) (base_im _) (by rw [a1]; exact h1) (least ν c + (j + 1)) (by rw [a1]; exact h2 (j + 1) (by omega)) ℓ' len right
    have t := (h3 (j + 1) (by omega)).1
    rw [term_norm] at t
    rw [term, takes_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    calc _ ≤ ‖turning (base (c * α)) (least ν c + (j + 1))‖⁻¹ * (K * ‖turning (base (c * α + (κ - 1))) (least ν c + (j + 1))‖) := mul_le_mul_of_nonneg_left w (inv_nonneg.mpr (norm_nonneg _))
      _ = K * (‖turning (base (c * α)) (least ν c + (j + 1))‖⁻¹ * ‖turning (base (c * α + (κ - 1))) (least ν c + (j + 1))‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left t (by linarith)

section limits

/-- A statement about all rows of the state follows from one about a choice of one row at each scale. -/
theorem select {F : ℝ → ℕ → ℂ} {x : ℂ} (h : ∀ n : ℝ → ℕ, (∀ c, n c ≤ width c) → Tendsto (fun c => F c (n c)) atTop (𝓝 x)) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ c in atTop, ∀ j ≤ width c, ‖F c j - x‖ ≤ ε := by
  classical
  let n : ℝ → ℕ := fun c => if e : ∃ j ≤ width c, ε < ‖F c j - x‖ then e.choose else 0
  have hn : ∀ c, n c ≤ width c := fun c => by
    simp only [n]
    split_ifs with e
    · exact e.choose_spec.1
    · exact Nat.zero_le _
  filter_upwards [(h n hn).eventually (Metric.ball_mem_nhds x ε0)] with c hc j hj
  by_contra bad
  have e : ∃ j ≤ width c, ε < ‖F c j - x‖ := ⟨j, hj, not_le.mp bad⟩
  have v : n c = e.choose := by simp only [n]; rw [dif_pos e]
  have b := e.choose_spec.2
  rw [← v] at b
  rw [dist_eq_norm] at hc
  linarith

variable {n : ℝ → ℕ}

theorem count_limit (ν0 : 0 ≤ ν) (hn : ∀ c, n c ≤ width c) (d : ℕ) : Tendsto (fun c => ((least ν c + n c + d : ℕ) : ℝ) / c) atTop (𝓝 ν) := by
  have a : Tendsto (fun c : ℝ => ((least ν c : ℕ) : ℝ) / c) atTop (𝓝 ν) := tendsto_nat_floor_mul_div_atTop ν0
  have b : Tendsto (fun c : ℝ => ((n c : ℕ) : ℝ) / c) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ width_small
    · filter_upwards [eventually_gt_atTop 0] with c c0
      positivity
    · filter_upwards [eventually_gt_atTop 0] with c c0
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn c) c0.le
  have e : Tendsto (fun c : ℝ => (d : ℝ) / c) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have := (a.add b).add e
  rw [add_zero, add_zero] at this
  refine this.congr fun c => ?_
  push_cast
  ring

theorem base_limit (α0 : 0 < α) (κ : ℝ) : Tendsto (fun c : ℝ => (base (c * α + κ)).1 / (c : ℂ)) atTop (𝓝 (α : ℂ)) := by
  have := (tendsto_const_nhds (x := (α : ℂ)) (f := atTop)).add (small_shift (C := fun c : ℝ => c) tendsto_id κ)
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ((1 - κ) / α)] with c c0 h
  rw [div_le_iff₀ α0] at h
  have cz : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c0.ne'
  rw [base_eq (by linarith)]
  push_cast
  field_simp

theorem post_limit {ρ : ℝ} (h : 1 / 2 < ρ) (τ : ℝ) : Tendsto (fun c : ℝ => (post h (c * τ)).1 / (c : ℂ)) atTop (𝓝 (τ * Complex.I)) := by
  have := (tendsto_const_nhds (x := (τ * Complex.I : ℂ)) (f := atTop)).add (small_shift (C := fun c : ℝ => c) tendsto_id ρ)
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c c0
  have cz : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c0.ne'
  show _ = (((c * τ : ℝ) : ℂ) * Complex.I + ρ) / c
  push_cast
  field_simp

theorem spot_limit (α0 : 0 < α) (ν0 : 0 ≤ ν) (κ : ℝ) (hn : ∀ c, n c ≤ width c) (d : ℕ) : Tendsto (fun c : ℝ => (spot (base (c * α + κ)) (least ν c + n c + d)).1 / (c : ℂ)) atTop (𝓝 ((α : ℂ) + 2 * ν)) := by
  have a := (Complex.continuous_ofReal.tendsto ν).comp (count_limit ν0 hn d)
  refine ((base_limit α0 κ).add (a.const_mul 2)).congr fun c => ?_
  simp only [spot, Function.comp]
  push_cast
  ring

/-- The limit of the number for the last operator. -/
theorem turn_limit {a : ℝ → Right} {y : ℝ → ℂ} {k : ℝ → ℕ} {A : ℝ} {w : ℂ} (ha : Tendsto (fun c => (a c).1 / (c : ℂ)) atTop (𝓝 (A : ℂ))) (hy : Tendsto (fun c => y c / (c : ℂ)) atTop (𝓝 w)) (hk : Tendsto (fun c => (k c : ℝ) / c) atTop (𝓝 ν)) (A0 : 0 < A) (w0 : 0 ≤ w.re) (ν0 : 0 ≤ ν) :
    Tendsto (fun c => Evenly.turn (a c) (y c) (k c)) atTop (𝓝 (2 * ν * (root (w + A + 2 * ν) / root (w + A)) / (w + A + 2 * ν))) := by
  have g := (number_limits (C := fun c : ℝ => c) tendsto_id ha hy hk A0 w0 ν0).1
  have k' := (Complex.continuous_ofReal.tendsto ν).comp hk
  have d : Tendsto (fun c : ℝ => (y c + (spot (a c) (k c)).1 - 1) / (c : ℂ)) atTop (𝓝 (w + A + 2 * ν)) := by
    have := ((hy.add ha).add (k'.const_mul 2)).sub (small_shift (C := fun c : ℝ => c) tendsto_id 1)
    rw [sub_zero] at this
    refine this.congr fun c => ?_
    simp only [spot, Function.comp]
    push_cast
    ring
  have p1 : 0 < (w + A + 2 * ν).re := by
    rw [Complex.add_re, Complex.add_re, Complex.ofReal_re, show ((2 : ℂ) * ν) = ((2 * ν : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    linarith
  refine (((k'.const_mul 2).mul g).div d (ne_of_re p1)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c c0
  have cz : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c0.ne'
  show 2 * (((k c : ℝ) / c : ℝ) : ℂ) * gain (a c) (y c) (k c) / ((y c + (spot (a c) (k c)).1 - 1) / c) = _
  rw [Evenly.turn]
  push_cast
  field_simp

/-- The far end of the row. -/
theorem far_re (α0 : 0 < α) (ν0 : 0 ≤ ν) : 0 ≤ ((α : ℂ) + 2 * ν).re := by
  rw [show (α : ℂ) + 2 * ν = ((α + 2 * ν : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  positivity

/-- The factor between the lengths of two neighbouring rows has a limit. -/
theorem step_limit (α0 : 0 < α) (ν0 : 0 ≤ ν) (hn : ∀ c, n c ≤ width c) : Tendsto (fun c => step (c * α) (least ν c + n c)) atTop (𝓝 (ν / (α + 2 * ν))) := by
  have b := base_limit α0 0
  have s := spot_limit α0 ν0 0 hn 0
  have t := turn_limit b s (count_limit ν0 hn 1) α0 (far_re α0 ν0) ν0
  have l := (number_limits (C := fun c : ℝ => c) tendsto_id b s (count_limit ν0 hn 0) α0 (far_re α0 ν0) ν0).2
  have p := (Complex.continuous_re.tendsto _).comp (t.mul l)
  have r1 := root_ne ((α : ℂ) + 2 * ν + α + 2 * ν)
  have r2 := root_ne ((α : ℂ) + 2 * ν + α)
  have v : (2 * (ν : ℂ) * (root ((α : ℂ) + 2 * ν + α + 2 * ν) / root ((α : ℂ) + 2 * ν + α)) / ((α : ℂ) + 2 * ν + α + 2 * ν) * (root ((α : ℂ) + 2 * ν + α) / root ((α : ℂ) + 2 * ν + α + 2 * ν))).re = ν / (α + 2 * ν) := by
    have z : ((α : ℂ) + 2 * ν) ≠ 0 := by
      rw [show (α : ℂ) + 2 * ν = ((α + 2 * ν : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have e : 2 * (ν : ℂ) * (root ((α : ℂ) + 2 * ν + α + 2 * ν) / root ((α : ℂ) + 2 * ν + α)) / ((α : ℂ) + 2 * ν + α + 2 * ν) * (root ((α : ℂ) + 2 * ν + α) / root ((α : ℂ) + 2 * ν + α + 2 * ν)) = ((ν / (α + 2 * ν) : ℝ) : ℂ) := by
      rw [show ((α : ℂ) + 2 * ν + α + 2 * ν) = 2 * ((α : ℂ) + 2 * ν) by ring] at r1 ⊢
      push_cast
      field_simp
    rw [e, Complex.ofReal_re]
  rw [v] at p
  refine p.congr' ?_
  filter_upwards [eventually_ge_atTop (1 / α)] with c hc
  rw [div_le_iff₀ α0] at hc
  have := step_turn (A := c * α) (by linarith) (least ν c + n c)
  simp only [Function.comp, add_zero]
  rw [← this, Complex.ofReal_re]

end limits

section parts
variable {T : Bool → Bool → Waves →ₗ[ℂ] Waves}

theorem ub_sum (m : ℕ) (v : ℕ → Waves) : ub (on T (∑ j ∈ Finset.range m, v j)) = ∑ j ∈ Finset.range m, ub (on T (v j)) :=
  map_sum ((1 / 2 : ℂ) • T false false + (1 / 2 : ℂ) • T true true - (Complex.I / 2) • T false true + (Complex.I / 2) • T true false) v _

theorem bu_sum (m : ℕ) (v : ℕ → Waves) : bu (on T (∑ j ∈ Finset.range m, v j)) = ∑ j ∈ Finset.range m, bu (on T (v j)) :=
  map_sum ((1 / 2 : ℂ) • T false false + (1 / 2 : ℂ) • T true true + (Complex.I / 2) • T false true - (Complex.I / 2) • T true false) v _

theorem uu_sum (m : ℕ) (v : ℕ → Waves) : uu (on T (∑ j ∈ Finset.range m, v j)) = ∑ j ∈ Finset.range m, uu (on T (v j)) :=
  map_sum ((1 / 2 : ℂ) • T false false - (1 / 2 : ℂ) • T true true + (Complex.I / 2) • T false true + (Complex.I / 2) • T true false) v _

theorem bb_sum (m : ℕ) (v : ℕ → Waves) : bb (on T (∑ j ∈ Finset.range m, v j)) = ∑ j ∈ Finset.range m, bb (on T (v j)) :=
  map_sum ((1 / 2 : ℂ) • T false false - (1 / 2 : ℂ) • T true true - (Complex.I / 2) • T false true - (Complex.I / 2) • T true false) v _

theorem bb_smul (k : ℂ) (q : Waves) : bb (on T (k • q)) = k • bb (on T q) := by
  simp only [bb, on, map_smul]; module

end parts

/-- **To add a mixed wave at the end of the row is almost to multiply by a number.** -/
theorem mixed_near {R : ℝ} (R0 : 0 ≤ R) : ∃ K G : ℝ, 0 ≤ K ∧ 4 ≤ G ∧ ∀ a : Right, a.1.im = 0 → G ≤ a.1.re → ∀ N : ℕ, (N : ℝ) ≤ R * a.1.re →
    ‖ub (on (fun c d => create c d (spot a N)) (turning a N)) - loss a (spot a N).1 N • turning a N‖ ^ 2 ≤ K / √a.1.re * ‖turning a N‖ ^ 2 := by
  obtain ⟨K, G, K1, G4, h⟩ := held R0 1
  refine ⟨24 * K ^ 2, G, by positivity, G4, fun a ha hG N hN => ?_⟩
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have zr : a.1.re ≤ (spot a N).1.re := by rw [spot_re]; linarith
  have z4 : 4 ≤ (spot a N).1.re := by linarith
  have zi : (spot a N).1.im = 0 := by rw [spot_im, ha]
  have bar : (spot a N).bar = spot a N := Subtype.ext (Complex.conj_eq_iff_im.mpr zi)
  have ez : (spot a N).1 = (((spot a N).1.re : ℝ) : ℂ) := Complex.ext (by rw [Complex.ofReal_re]) (by rw [zi, Complex.ofReal_im])
  obtain ⟨l, l0, l1, hl⟩ := loss_real ha (x := (spot a N).1.re) (by linarith) hN R0
  rw [← ez] at hl
  have l0' : 0 ≤ l := le_trans (by positivity) l0
  set w := turning a N with hw
  set U := ub (on (fun c d => create c d (spot a N)) w) with hU
  have less := (turning_known a (spot a N) N).less
  have up := mixed_le z4 w (R := K * ‖w‖) fun c d => by
    rw [bar]
    exact h a ha hG N hN [((c, d), spot a N)] rfl fun x hx => by rw [List.mem_singleton.mp hx]; show 1 ≤ (spot a N).1.re; linarith
  rw [bar, less, hl, norm_smul, Complex.norm_real, Real.norm_of_nonneg l0'] at up
  have cross : ⟪U, (l : ℂ) • w⟫_ℂ = ((l ^ 2 * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [hU, adjoint_ub, bar, show bu (on (fun c d => remove c d (spot a N)) ((l : ℂ) • w)) = (l : ℂ) • ((l : ℂ) • w) by rw [bu_smul, less, hl], inner_smul_right, inner_smul_right, ← sq_inner]
    push_cast
    ring
  have ex : ‖U - (l : ℂ) • w‖ ^ 2 = ‖U‖ ^ 2 - l ^ 2 * ‖w‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, cross, norm_smul, Complex.norm_real, Real.norm_of_nonneg l0']
    show ‖U‖ ^ 2 - 2 * ((l ^ 2 * ‖w‖ ^ 2 : ℝ) : ℂ).re + _ = _
    rw [Complex.ofReal_re]
    ring
  rw [hl, ex]
  have W := norm_nonneg w
  have s1 : 1 ≤ √(spot a N).1.re := Real.one_le_sqrt.mpr (by linarith)
  have s0 : 0 < √(spot a N).1.re := by linarith
  have sq := pow_le_pow_left₀ (norm_nonneg U) up 2
  have e : (l * ‖w‖ + 4 * (K * ‖w‖) / √(spot a N).1.re) ^ 2 = l ^ 2 * ‖w‖ ^ 2 + (8 * l * K + 16 * K ^ 2 / √(spot a N).1.re) / √(spot a N).1.re * ‖w‖ ^ 2 := by
    field_simp
    ring
  rw [e] at sq
  have c1 : 8 * l * K + 16 * K ^ 2 / √(spot a N).1.re ≤ 24 * K ^ 2 := by
    have : 16 * K ^ 2 / √(spot a N).1.re ≤ 16 * K ^ 2 := div_le_self (by positivity) s1
    nlinarith [mul_le_mul_of_nonneg_right l1 (by linarith : 0 ≤ K)]
  have a0 : 0 < √a.1.re := Real.sqrt_pos.mpr (by linarith)
  have c2 : (8 * l * K + 16 * K ^ 2 / √(spot a N).1.re) / √(spot a N).1.re ≤ 24 * K ^ 2 / √a.1.re :=
    div_le_div₀ (by positivity) c1 a0 (Real.sqrt_le_sqrt zr)
  linarith [mul_le_mul_of_nonneg_right c2 (sq_nonneg ‖w‖)]

section sees
variable (α ν)

/-- The numbers for the four operators at the instant `τ`. -/
noncomputable def gg (τ : ℝ) : ℂ := root (τ * Complex.I + α + 2 * ν) / root (τ * Complex.I + α)
noncomputable def ll (τ : ℝ) : ℂ := root (τ * Complex.I + α) / root (τ * Complex.I + α + 2 * ν)
noncomputable def hh (τ : ℝ) : ℂ := 2 * ν * gg α ν τ / (τ * Complex.I + α + 2 * ν) / (√(ν / (α + 2 * ν)) : ℝ) * (root ((α : ℂ) + 2 * ν + α) / root ((α : ℂ) + 2 * ν + α + 2 * ν))

variable {α ν}

theorem instant_re (τ : ℝ) : 0 ≤ (τ * Complex.I : ℂ).re := by simp

/-- The first two numbers. -/
theorem sees_plain (α0 : 0 < α) (ν0 : 0 ≤ ν) (κ : ℝ) {ρ : ℝ} (h : 1 / 2 < ρ) (τ : ℝ) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ c in atTop,
    ‖ub (on (fun a b => remove a b (post h (c * τ))) (turned α ν c κ)) - gg α ν τ • turned α ν c κ‖ ≤ ε * √(width c) ∧ ‖bu (on (fun a b => remove a b (post h (c * τ))) (turned α ν c κ)) - ll α ν τ • turned α ν c κ‖ ≤ ε * √(width c) := by
  obtain ⟨L, L1, hL⟩ := term_between α0 ν0 κ
  have L0 : 0 < L := by linarith
  have lim := fun (n : ℝ → ℕ) (hn : ∀ c, n c ≤ width c) => number_limits (C := fun c : ℝ => c) tendsto_id (base_limit α0 κ) (post_limit h τ) (count_limit ν0 hn 0) α0 (instant_re τ) ν0
  have p : 0 < ε / L := by positivity
  filter_upwards [hL, select (F := fun c j => gain (base (c * α + κ)) (post h (c * τ)).1 (least ν c + j)) (fun n hn => (lim n hn).1) p, select (F := fun c j => loss (base (c * α + κ)) (post h (c * τ)).1 (least ν c + j)) (fun n hn => (lim n hn).2) p] with c h1 h2 h3
  have one : ∀ {f : ℕ → ℂ} {x : ℂ}, (∀ j ≤ width c, ‖f j - x‖ ≤ ε / L) → ‖∑ j ∈ Finset.range (width c), f (j + 1) • term α ν c κ (j + 1) - x • ∑ j ∈ Finset.range (width c), term α ν c κ (j + 1)‖ ≤ ε * √(width c) := fun {f x} hf => by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    have := sum_le (v := fun j => f (j + 1) • term α ν c κ (j + 1) - x • term α ν c κ (j + 1)) (M := least ν c + 1) (n := 0) (m := width c) (X := ε) ε0.le (fun j => by
      have := term_band (α := α) (ν := ν) c κ (j + 1)
      push_cast at this ⊢
      rw [show ((least ν c : ℤ) + 1 + j) = least ν c + (j + 1) by ring, sub_zero, add_zero]
      exact sub_mem (Submodule.smul_mem _ _ this) (Submodule.smul_mem _ _ this)) fun j hj => by
        beta_reduce
        rw [← sub_smul, norm_smul]
        calc _ ≤ ε / L * L := mul_le_mul (hf (j + 1) (by omega)) (h1 (j + 1) (by omega)).1 (norm_nonneg _) p.le
          _ = ε := by field_simp
    simpa using this
  constructor
  · rw [turned, ub_sum]
    refine le_trans (le_of_eq ?_) (one h2)
    refine congrArg (fun x => ‖x - _‖) (Finset.sum_congr rfl fun j _ => ?_)
    rw [term, ub_smul, (turning_known _ (post h (c * τ)) _).more, smul_comm]
  · rw [turned, bu_sum]
    refine le_trans (le_of_eq ?_) (one h3)
    refine congrArg (fun x => ‖x - _‖) (Finset.sum_congr rfl fun j _ => ?_)
    rw [term, bu_smul, (turning_known _ (post h (c * τ)) _).less, smul_comm]

theorem sees_none (c κ : ℝ) (y : Right) : uu (on (fun a b => remove a b y) (turned α ν c κ)) = 0 := by
  rw [turned, uu_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [term, uu_smul, (turning_known _ y _).none, smul_zero]

/-- The last number. -/
theorem sees_turn (α0 : 0 < α) (ν0 : 0 < ν) (κ : ℝ) {ρ : ℝ} (h : 1 / 2 < ρ) (τ : ℝ) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ c in atTop,
    ‖bb (on (fun a b => remove a b (post h (c * τ))) (turned α ν c κ)) - hh α ν τ • turned α ν c κ‖ ≤ ε * √(width c) := by
  obtain ⟨L, L1, hL⟩ := term_between α0 ν0.le κ
  obtain ⟨K, G, K0, G4, near⟩ := mixed_near (ratio_pos α0 ν0.le)
  have L0 : 0 < L := by linarith
  -- the numbers and their limits
  set uL : ℂ := 2 * ν * gg α ν τ / (τ * Complex.I + α + 2 * ν) / (√(ν / (α + 2 * ν)) : ℝ) with huL
  set lL : ℂ := root ((α : ℂ) + 2 * ν + α) / root ((α : ℂ) + 2 * ν + α + 2 * ν) with hlL
  have hv : hh α ν τ = uL * lL := rfl
  let U : ℝ → ℕ → ℂ := fun c j => Evenly.turn (base (c * α + κ)) (post h (c * τ)).1 (least ν c + j + 1) / (√(step (c * α) (least ν c + j)) : ℝ)
  let Z : ℝ → ℕ → ℂ := fun c j => loss (base (c * α + κ)) (spot (base (c * α + κ)) (least ν c + j)).1 (least ν c + j)
  have sp : 0 < ν / (α + 2 * ν) := by positivity
  have limU : ∀ n : ℝ → ℕ, (∀ c, n c ≤ width c) → Tendsto (fun c => U c (n c)) atTop (𝓝 uL) := fun n hn => by
    have a := turn_limit (base_limit α0 κ) (post_limit h τ) (count_limit ν0.le hn 1) α0 (instant_re τ) ν0.le
    have b := (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp (step_limit α0 ν0.le hn))
    exact a.div b (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr sp).ne')
  have limZ : ∀ n : ℝ → ℕ, (∀ c, n c ≤ width c) → Tendsto (fun c => Z c (n c)) atTop (𝓝 lL) := fun n hn => by
    have := (number_limits (C := fun c : ℝ => c) tendsto_id (base_limit α0 κ) (spot_limit α0 ν0.le κ hn 0) (count_limit ν0.le hn 0) α0 (far_re α0 ν0.le) ν0.le).2
    exact this
  -- small numbers
  set B := ‖uL‖ + 1 with hB
  have B0 : 0 < B := by positivity
  set η := ε / (3 * L) with hη
  have η0 : 0 < η := by positivity
  set θ := ε / (15 * B * L) with hθ
  have θ0 : 0 < θ := by positivity
  have root0 : Tendsto (fun c : ℝ => K / √(c * α + κ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (sqrt_large.comp (tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const α0)))
  have big : Tendsto (fun c => ε / 3 * √(width c)) atTop atTop := (sqrt_large.comp width_large).const_mul_atTop (by positivity)
  filter_upwards [hL, fits α0 ν0.le κ G, fits α0 ν0.le 0 1, select (F := fun c j => U c j * Z c j) (fun n hn => (limU n hn).mul (limZ n hn)) η0, select limU one_pos,
    root0.eventually (Iio_mem_nhds (pow_pos θ0 2)), big.eventually (eventually_ge_atTop (2 * L * ‖hh α ν τ‖))] with c h1 ⟨h2, h2'⟩ ⟨h3, _⟩ h4 h5 h6 h7
  rw [add_zero] at h3
  set y := post h (c * τ) with hy
  set b := base (c * α + κ) with hb
  have br : b.1.re = c * α + κ := base_re (by linarith)
  let e : ℕ → Waves := fun j => ub (on (fun a d => create a d (spot b (least ν c + j))) (term α ν c κ j)) - Z c j • term α ν c κ j
  -- one row
  have row : ∀ j, bb (on (fun a d => remove a d y) (term α ν c κ (j + 1))) = (U c j * Z c j) • term α ν c κ j + U c j • e j := fun j => by
    have s0 := row_pos (A := c * α) (by linarith) (least ν c + j)
    have s1 := row_pos (A := c * α) (by linarith) (least ν c + j + 1)
    have sq := step_sq (A := c * α) (by linarith) (least ν c + j)
    have st := step_pos (A := c * α) (by linarith) (least ν c + j)
    have len : ‖turning (base (c * α)) (least ν c + j + 1)‖ = √(step (c * α) (least ν c + j)) * ‖turning (base (c * α)) (least ν c + j)‖ := by
      rw [← Real.sqrt_sq s1.le, sq, Real.sqrt_mul st.le, Real.sqrt_sq s0.le]
    have eU : ((‖turning (base (c * α)) (least ν c + j + 1)‖⁻¹ : ℝ) : ℂ) * Evenly.turn b y.1 (least ν c + j + 1) = U c j * ((‖turning (base (c * α)) (least ν c + j)‖⁻¹ : ℝ) : ℂ) := by
      rw [len, mul_inv]
      simp only [U]
      push_cast
      ring
    have k := (turning_known b y (least ν c + j + 1)).turn
    rw [show term α ν c κ (j + 1) = ((‖turning (base (c * α)) (least ν c + j + 1)‖⁻¹ : ℝ) : ℂ) • turning b (least ν c + j + 1) from rfl, bb_smul, k, smul_smul, eU]
    simp only [e]
    rw [show term α ν c κ j = ((‖turning (base (c * α)) (least ν c + j)‖⁻¹ : ℝ) : ℂ) • turning b (least ν c + j) from rfl, ub_smul]
    show _ • ub (on (fun a d => create a d (spot b (least ν c + j))) (turning b (least ν c + j))) = _
    module
  have small : ∀ j ≤ width c, ‖e j‖ ≤ θ * L := fun j hj => by
    have q := near b (base_im _) (by rw [br]; exact h2) (least ν c + j) (by rw [br]; exact h2' j hj)
    have ee : e j = ((‖turning (base (c * α)) (least ν c + j)‖⁻¹ : ℝ) : ℂ) • (ub (on (fun a d => create a d (spot b (least ν c + j))) (turning b (least ν c + j))) - Z c j • turning b (least ν c + j)) := by
      simp only [e]
      rw [show term α ν c κ j = ((‖turning (base (c * α)) (least ν c + j)‖⁻¹ : ℝ) : ℂ) • turning b (least ν c + j) from rfl, ub_smul]
      module
    have q' : ‖ub (on (fun a d => create a d (spot b (least ν c + j))) (turning b (least ν c + j))) - Z c j • turning b (least ν c + j)‖ ≤ θ * ‖turning b (least ν c + j)‖ := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      refine q.trans ?_
      rw [mul_pow, br]
      exact mul_le_mul_of_nonneg_right (le_of_lt h6) (sq_nonneg _)
    have t := (h1 j hj).1
    rw [term_norm] at t
    rw [ee, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    calc _ ≤ ‖turning (base (c * α)) (least ν c + j)‖⁻¹ * (θ * ‖turning b (least ν c + j)‖) := mul_le_mul_of_nonneg_left q' (inv_nonneg.mpr (norm_nonneg _))
      _ = θ * (‖turning (base (c * α)) (least ν c + j)‖⁻¹ * ‖turning b (least ν c + j)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left t θ0.le
  -- the three parts
  have split : bb (on (fun a d => remove a d y) (turned α ν c κ)) - hh α ν τ • turned α ν c κ = ∑ j ∈ Finset.range (width c), (U c j * Z c j - hh α ν τ) • term α ν c κ j + ∑ j ∈ Finset.range (width c), U c j • e j + hh α ν τ • (term α ν c κ 0 - term α ν c κ (width c)) := by
    rw [← Finset.sum_range_sub' (fun j => term α ν c κ j), Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, turned, bb_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [row]
    module
  have p1 : ‖∑ j ∈ Finset.range (width c), (U c j * Z c j - hh α ν τ) • term α ν c κ j‖ ≤ ε / 3 * √(width c) := by
    have := sum_le (v := fun j => (U c j * Z c j - hh α ν τ) • term α ν c κ j) (M := least ν c) (n := 0) (m := width c) (X := ε / 3) (by positivity) (fun j => by
      have := term_band (α := α) (ν := ν) c κ j
      push_cast
      rw [sub_zero, add_zero]
      exact Submodule.smul_mem _ _ this) fun j hj => by
        rw [norm_smul]
        calc _ ≤ η * L := mul_le_mul (h4 j (by omega)) (h1 j (by omega)).1 (norm_nonneg _) η0.le
          _ = ε / 3 := by rw [hη]; field_simp
    simpa using this
  have p2 : ‖∑ j ∈ Finset.range (width c), U c j • e j‖ ≤ ε / 3 * √(width c) := by
    have := sum_le (v := fun j => U c j • e j) (M := least ν c) (n := 1) (m := width c) (X := ε / 15) (by positivity) (fun j => by
      have t := term_band (α := α) (ν := ν) c κ j
      have m := fun a d => step_band (T := fun a d => create a d (spot b (least ν c + j))) (fun a d q => charge_create a d _ q) t a d
      push_cast
      refine Submodule.smul_mem _ _ (sub_mem ?_ (Submodule.smul_mem _ _ (band_wide (by omega) (by omega) t)))
      exact add_mem (sub_mem (add_mem (Submodule.smul_mem _ _ (m _ _)) (Submodule.smul_mem _ _ (m _ _))) (Submodule.smul_mem _ _ (m _ _))) (Submodule.smul_mem _ _ (m _ _))) fun j hj => by
        rw [norm_smul]
        have : ‖U c j‖ ≤ B := by
          have := norm_add_le (U c j - uL) uL
          rw [sub_add_cancel] at this
          linarith [h5 j (by omega)]
        calc _ ≤ B * (θ * L) := mul_le_mul this (small j (by omega)) (norm_nonneg _) B0.le
          _ = ε / 15 := by rw [hθ]; field_simp
    refine this.trans (le_of_eq ?_)
    push_cast
    ring
  have p3 : ‖hh α ν τ • (term α ν c κ 0 - term α ν c κ (width c))‖ ≤ ε / 3 * √(width c) := by
    refine le_trans ?_ h7
    rw [norm_smul]
    have := norm_sub_le (term α ν c κ 0) (term α ν c κ (width c))
    have := (h1 0 (Nat.zero_le _)).1
    have := (h1 (width c) le_rfl).1
    calc _ ≤ ‖hh α ν τ‖ * (2 * L) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ = _ := by ring
  rw [split]
  refine (norm_add_le _ _).trans ?_
  linarith [norm_add_le (∑ j ∈ Finset.range (width c), (U c j * Z c j - hh α ν τ) • term α ν c κ j) (∑ j ∈ Finset.range (width c), U c j • e j)]

/-- The numbers in the old directions. -/
noncomputable def tones (α ν : ℝ) (a b : Bool) (τ : ℝ) : ℂ := match a, b with
  | false, false => 1 / 2 * (hh α ν τ + gg α ν τ + ll α ν τ)
  | true, true => 1 / 2 * (gg α ν τ + ll α ν τ - hh α ν τ)
  | false, true => Complex.I / 2 * (hh α ν τ + gg α ν τ - ll α ν τ)
  | true, false => Complex.I / 2 * (hh α ν τ + ll α ν τ - gg α ν τ)

theorem turned_sees (α0 : 0 < α) (ν0 : 0 < ν) (κ : ℝ) (a b : Bool) {ρ : ℝ} (h : 1 / 2 < ρ) (τ : ℝ) : (fun c => remove a b (post h (c * τ)) (turned α ν c κ) - tones α ν a b τ • turned α ν c κ) =o[atTop] size (turned α ν) := by
  refine isLittleO_iff.mpr fun {ε} ε0 => ?_
  filter_upwards [sees_plain α0 ν0.le κ h τ (half_pos ε0), sees_turn α0 ν0 κ h τ (half_pos ε0), turned_size α0 ν0.le] with c ⟨h1, h2⟩ h3 h4
  rw [h4, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  set S := turned α ν c κ
  have none := sees_none (α := α) (ν := ν) c κ (post h (c * τ))
  have e := back_parts (on (fun a b => remove a b (post h (c * τ))) S) a b
  rw [none] at e
  set X := ub (on (fun a b => remove a b (post h (c * τ))) S)
  set Y := bu (on (fun a b => remove a b (post h (c * τ))) S)
  set W := bb (on (fun a b => remove a b (post h (c * τ))) S)
  have hI : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
  have hH : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have three : ∀ {x y z : Waves}, ‖x‖ ≤ ε / 2 * √(width c) → ‖y‖ ≤ ε / 2 * √(width c) → ‖z‖ ≤ ε / 2 * √(width c) → ∀ {k : ℂ}, ‖k‖ = 1 / 2 → ‖k • (x + y + z)‖ ≤ ε * √(width c) := fun {x y z} hx hy hz {k} hk => by
    rw [norm_smul, hk]
    have := norm_add₃_le (a := x) (b := y) (c := z)
    have : 0 ≤ ε * √(width c) := by positivity
    linarith
  have n1 : ‖-(X - gg α ν τ • S)‖ ≤ ε / 2 * √(width c) := by rwa [norm_neg]
  have n2 : ‖-(Y - ll α ν τ • S)‖ ≤ ε / 2 * √(width c) := by rwa [norm_neg]
  have n3 : ‖-(W - hh α ν τ • S)‖ ≤ ε / 2 * √(width c) := by rwa [norm_neg]
  rw [show remove a b (post h (c * τ)) S = on (fun a b => remove a b (post h (c * τ))) S a b from rfl, e]
  cases a <;> cases b
  · refine le_trans (le_of_eq (congrArg norm ?_)) (three h3 h1 h2 hH)
    simp only [tones]; module
  · refine le_trans (le_of_eq (congrArg norm ?_)) (three h3 h1 n2 hI)
    simp only [tones]; module
  · refine le_trans (le_of_eq (congrArg norm ?_)) (three h3 n1 h2 hI)
    simp only [tones]; module
  · refine le_trans (le_of_eq (congrArg norm ?_)) (three n3 h1 h2 hH)
    simp only [tones]; module

/-- **The state has a definite geometry at large scales.** -/
theorem turned_solid (α0 : 0 < α) (ν0 : 0 < ν) : Solid (turned α ν) (tones α ν) where
  slid κ _ hk := turned_slid α0 ν0.le κ hk
  tame κ := turned_tame α0 ν0.le κ
  sees κ a b _ h τ := turned_sees α0 ν0 κ a b h τ
  lasts κ := turned_lasts α0 ν0.le κ
  there := by
    filter_upwards [turned_size α0 ν0.le, width_large.eventually (eventually_gt_atTop 0)] with c h1 h2
    rw [h1]
    exact Real.sqrt_pos.mpr h2

end sees

#print axioms ratio_pos
#print axioms sqrt_large
#print axioms width_large
#print axioms width_small
#print axioms fits
#print axioms term_band
#print axioms term_norm
#print axioms term_between
#print axioms sum_le
#print axioms turned_size
#print axioms turned_slid
#print axioms turned_lasts
#print axioms takes_sum
#print axioms turned_tame
#print axioms select
#print axioms count_limit
#print axioms base_limit
#print axioms post_limit
#print axioms spot_limit
#print axioms turn_limit
#print axioms far_re
#print axioms step_limit
#print axioms ub_sum
#print axioms bu_sum
#print axioms uu_sum
#print axioms bb_sum
#print axioms bb_smul
#print axioms mixed_near
#print axioms instant_re
#print axioms sees_plain
#print axioms sees_none
#print axioms sees_turn
#print axioms turned_sees
#print axioms turned_solid
end Turns
