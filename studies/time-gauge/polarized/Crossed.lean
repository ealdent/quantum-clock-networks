import Weber

/- **The other entries of the metric.** In the state with many waves `T^{11}` the entry `M^{12}` goes to zero when the scale grows. The proof adds the waves one by one. Each wave makes the unwanted part larger by a factor that is close to one, and adds something that is smaller than one over the number of waves. -/
namespace Crossed
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Crest Meek Gathered Weber
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

/-- The rule for two letters that are taken away one after the other. -/
theorem lower_order (u v : Right) (a b c d : Bool) (q : State) : (v.1 - u.1) • lower a b u (lower c d v q) + lower c b u (lower a d v q) = (v.1 - u.1) • lower c d v (lower a b u q) + lower c b v (lower a d u q) := Symmetric.known fun p => by
  have h := congrArg (fun x => product x q) (order v u c d a b p)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, product_entry] at h ⊢
  rw [product_comm p] at *
  exact h

/-- **The length of a state with one more wave**, for any state. -/
theorem make_sq (a b : Bool) (z : Right) (q : Waves) : ‖create a b z q‖ ^ 2 = 2 * z.1.re / (2 * z.1.re - 1) * ‖remove a b z.bar q‖ ^ 2 + 2 * z.1.re / ((2 * z.1.re) ^ 2 - 1) * ‖remove a (!b) z.bar q‖ ^ 2 := by
  have z2 := z.2
  have s : z.bar.1 + z.1 = ((2 * z.1.re : ℝ) : ℂ) := by
    show conj z.1 + z.1 = _
    rw [add_comm, Complex.add_conj]
  have n1 : (((2 * z.1.re : ℝ) : ℂ)) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have n2 : (((2 * z.1.re : ℝ) : ℂ)) + 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have pull : ∀ b (p : Waves), ⟪q, create a b z p⟫_ℂ = ⟪remove a b z.bar q, p⟫_ℂ := fun b p => by rw [adjoint', bar_bar']
  have x := exchange a b a b z.bar z q
  rw [s] at x
  have e : remove a b z.bar (create a b z q) = ((((2 * z.1.re : ℝ) : ℂ)) ^ 2 - 1)⁻¹ • ((((2 * z.1.re : ℝ) : ℂ) * (((2 * z.1.re : ℝ) : ℂ) - 1)) • create a b z (remove a b z.bar q) + ((2 * z.1.re : ℝ) : ℂ) • create a b z (remove a b z.bar q)
      + ((((2 * z.1.re : ℝ) : ℂ) - 1) • create a b z (remove a b z.bar q) + create a b z (remove a b z.bar q) + ((((2 * z.1.re : ℝ) : ℂ) - 1) • create a (!b) z (remove a (!b) z.bar q) + create a (!b) z (remove a (!b) z.bar q)))) := by
    cases b
    · rw [add_comm ((((2 * z.1.re : ℝ) : ℂ) - 1) • create a false z (remove a false z.bar q) + create a false z (remove a false z.bar q))]
      simpa only [if_true, Fintype.sum_bool] using x
    · simpa only [if_true, Fintype.sum_bool] using x
  have h : ⟪create a b z q, create a b z q⟫_ℂ = ((2 * z.1.re : ℝ) / ((2 * z.1.re : ℝ) - 1) : ℂ) * ⟪remove a b z.bar q, remove a b z.bar q⟫_ℂ + ((2 * z.1.re : ℝ) / ((2 * z.1.re : ℝ) ^ 2 - 1) : ℂ) * ⟪remove a (!b) z.bar q, remove a (!b) z.bar q⟫_ℂ := by
    rw [adjoint, e]
    simp only [inner_smul_right, inner_add_right, pull]
    generalize ⟪remove a b z.bar q, remove a b z.bar q⟫_ℂ = A
    generalize ⟪remove a (!b) z.bar q, remove a (!b) z.bar q⟫_ℂ = B
    generalize ((2 * z.1.re : ℝ) : ℂ) = t at n1 n2 ⊢
    have f : t ^ 2 - 1 = (t - 1) * (t + 1) := by ring
    rw [f]
    field_simp
    ring
  simp only [inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  push_cast at h ⊢
  exact h

/-- **What one more wave does to the unwanted part.** -/
theorem cross_step (z : Right) (r : List Right) (y : Right) : remove true false y (create false false z (crest r)) = create false false z (remove true false y (crest r))
    + (gain r y.1 / (y.1 + z.1 - 1)) • create true false z (crest r) + (loss r y.1 / (y.1 + z.1 + 1)) • create false true z (crest r) := by
  have n1 := sum_ne' y z
  have n2 := dist_ne y z
  have x := exchange true false false false y z (crest r)
  have d : lower false false y (crest r) = gain r y.1 • crest r := down r y
  have l : lower true true y (crest r) = loss r y.1 • crest r := last r y
  have o : lower false true y (crest r) = 0 := side r y
  simp only [if_true, Fintype.sum_bool, d, l, o, map_smul, map_zero] at x
  refine x.trans ?_
  show _ = entry false false z (lower true false y (crest r)) + (gain r y.1 / (y.1 + z.1 - 1)) • entry true false z (crest r) + (loss r y.1 / (y.1 + z.1 + 1)) • entry false true z (crest r)
  have sq : (y.1 + z.1) ^ 2 - 1 = (y.1 + z.1 - 1) * (y.1 + z.1 + 1) := by ring
  rw [sq]
  match_scalars <;> field_simp

/-- A bound on a line holds everywhere to the right of it. -/
theorem from_line (r : List Right) {b X : ℝ} (hb : 1 ≤ b) (h : ∀ y : Right, y.1.re = b → ‖remove true false y (crest r)‖ ≤ X) (y : Right) (hy : b ≤ y.1.re) : ‖remove true false y (crest r)‖ ≤ X := by
  rcases hy.eq_or_lt with e | lt
  · exact h y e.symm
  let v := remove true false y (crest r)
  obtain ⟨s, hs⟩ := state_surjective (back v)
  let V : Set ℂ := {ζ | -(1 / 2) < ζ.im}
  let F : ℂ → ℂ := fun ζ => meet s (Entries.wipe true false (b - ζ * Complex.I) (letters r))
  have re : ∀ ζ : ℂ, ((b : ℂ) - ζ * Complex.I).re = b + ζ.im := fun ζ => by simp
  have calm : Calm V F := (Tied.const (V := V) s).pair ((Tied.const (letters r)).wipe (y := fun ζ : ℂ => (b : ℂ) - ζ * Complex.I) (by fun_prop) (fun ζ hζ => by
    have : -(1 / 2) < ζ.im := hζ
    rw [re]
    linarith) true false) meet
  have known : ∀ ζ : ℂ, ∀ w : Right, w.1 = b - ζ * Complex.I → F ζ = ⟪v, remove true false w (crest r)⟫_ℂ := fun ζ w hw => by
    rw [inner_eq, ← hs]
    show _ = product (state s) (lower true false w (crest r))
    rw [← letters_state, lower_state, product_state, hw]
  obtain ⟨C, hC⟩ := calm.2
  have e0 : 0 < y.1.re - b := by linarith
  have p := Haze.poisson (F := F) (δ := 1 / 2) (C := C) (by norm_num) (by simpa [V] using calm.1) (fun ζ hζ => hC ζ (show -(1 / 2) < ζ.im by linarith)) e0 (-y.1.im)
  have at_y : F (((-y.1.im : ℝ) : ℂ) + ((y.1.re - b : ℝ) : ℂ) * Complex.I) = ⟪v, v⟫_ℂ := known _ y (by
    refine Complex.ext ?_ ?_ <;> simp)
  rw [at_y] at p
  have low : ‖⟪v, v⟫_ℂ‖ ≤ ‖v‖ * X := by
    rw [← p]
    have : ‖v‖ * X = ∫ t : ℝ, Haze.haze (y.1.re - b) (-y.1.im) t * (‖v‖ * X) := by rw [integral_mul_const, Haze.haze_total e0, one_mul]
    rw [this]
    refine norm_integral_le_of_norm_le ((Haze.haze_integrable e0 _).mul_const _) (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Haze.haze_pos e0 _ _).le]
    refine mul_le_mul_of_nonneg_left ?_ (Haze.haze_pos e0 _ _).le
    have ht : 1 / 2 < ((b : ℂ) - (t : ℂ) * Complex.I).re := by rw [re, Complex.ofReal_im]; linarith
    rw [known t ⟨_, ht⟩ rfl]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h _ ?_) (norm_nonneg _))
    show ((b : ℂ) - (t : ℂ) * Complex.I).re = b
    rw [re, Complex.ofReal_im, add_zero]
  have sq : ‖⟪v, v⟫_ℂ‖ = ‖v‖ * ‖v‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow]
    simp [pow_two]
  rw [sq] at low
  rcases (norm_nonneg v).eq_or_lt with z | pos
  · refine (show ‖v‖ ≤ X from ?_)
    rw [← z]
    exact (norm_nonneg _).trans (h ⟨b, by simp; linarith⟩ (by simp))
  · exact le_of_mul_le_mul_left low pos

/-- The product, one over it, and the other product are all below one bound. -/
theorem factors_small {b g : ℝ} (hb : 1 ≤ b) (hg : 1 ≤ g) (r : List Right) (far : ∀ z ∈ r, b + g ≤ z.1.re) (y : Right) (hy : b ≤ y.1.re) :
    ‖gain r y.1‖ ≤ (1 + g⁻¹) ^ r.length ∧ 1 ≤ (1 + g⁻¹) ^ r.length * ‖gain r y.1‖ ∧ ‖loss r y.1‖ ≤ (1 + g⁻¹) ^ r.length := by
  induction r with
  | nil => simp [gain, loss]
  | cons z r ih =>
    obtain ⟨i1, i2, i3⟩ := ih fun w hw => far w (List.mem_cons_of_mem _ hw)
    have hz := far z List.mem_cons_self
    have g0 : 0 < g := by linarith
    have one : ∀ w : ℂ, g ≤ w.re → ‖w⁻¹‖ ≤ g⁻¹ := fun w hw => by
      rw [norm_inv]
      exact inv_anti₀ g0 (hw.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
    have r0 : g ≤ (y.1 + z.1).re := by rw [Complex.add_re]; linarith
    have r1 : g ≤ (y.1 + z.1 - 1).re := by rw [Complex.sub_re, Complex.add_re, Complex.one_re]; linarith
    have r2 : g ≤ (y.1 + z.1 + 1).re := by rw [Complex.add_re, Complex.add_re, Complex.one_re]; linarith
    have ne : ∀ w : ℂ, g ≤ w.re → w ≠ 0 := fun w hw e => by rw [e, Complex.zero_re] at hw; linarith
    have n0 := ne _ r0
    have n1 := ne _ r1
    have n2 := ne _ r2
    have f1 : ‖(y.1 + z.1) / (y.1 + z.1 - 1)‖ ≤ 1 + g⁻¹ := by
      rw [show (y.1 + z.1) / (y.1 + z.1 - 1) = 1 + (y.1 + z.1 - 1)⁻¹ by field_simp; ring]
      exact (norm_add_le _ _).trans (by rw [norm_one]; linarith [one _ r1])
    have f2 : ‖(y.1 + z.1 - 1) / (y.1 + z.1)‖ ≤ 1 + g⁻¹ := by
      rw [show (y.1 + z.1 - 1) / (y.1 + z.1) = 1 - (y.1 + z.1)⁻¹ by field_simp]
      exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [one _ r0])
    have f3 : ‖(y.1 + z.1) / (y.1 + z.1 + 1)‖ ≤ 1 + g⁻¹ := by
      rw [show (y.1 + z.1) / (y.1 + z.1 + 1) = 1 - (y.1 + z.1 + 1)⁻¹ by field_simp; ring]
      exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [one _ r2])
    have g1 : 0 ≤ g⁻¹ := by positivity
    rw [gain_cons, loss_cons, List.length_cons, norm_mul, norm_mul, pow_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_comm]
      exact mul_le_mul i1 f1 (norm_nonneg _) (by positivity)
    · have p : ‖(y.1 + z.1 - 1) / (y.1 + z.1)‖ * ‖(y.1 + z.1) / (y.1 + z.1 - 1)‖ = 1 := by
        rw [← norm_mul, div_mul_div_cancel₀ n0, div_self n1, norm_one]
      have q : 1 ≤ (1 + g⁻¹) * ‖(y.1 + z.1) / (y.1 + z.1 - 1)‖ := by
        exact p.symm.trans_le (mul_le_mul_of_nonneg_right f2 (norm_nonneg _))
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ ((1 + g⁻¹) ^ r.length * ‖gain r y.1‖) * ((1 + g⁻¹) * ‖(y.1 + z.1) / (y.1 + z.1 - 1)‖) := mul_le_mul i2 q zero_le_one (by positivity)
        _ = _ := by ring
    · rw [mul_comm]
      exact mul_le_mul i3 f3 (norm_nonneg _) (by positivity)

/-- A sum of squares below a square. -/
theorem below {x p q : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q) (h : x ^ 2 ≤ p ^ 2 + q ^ 2) : x ≤ p + q := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith [mul_nonneg p0 q0]

/-- **One step.** The unwanted part grows by a factor close to one and by a small amount. -/
theorem step {b g K x : ℝ} (hb : 1 ≤ b) (hg : 1 ≤ g) (hK : 1 ≤ K) (x0 : 0 ≤ x) (z : Right) (r : List Right) (hz : b + g ≤ z.1.re) (small : ∀ y : Right, b ≤ y.1.re → ‖gain r y.1‖ ≤ K ∧ 1 ≤ K * ‖gain r y.1‖ ∧ ‖loss r y.1‖ ≤ K)
    (ih : ∀ y : Right, b ≤ y.1.re → ‖remove true false y (crest r)‖ ≤ x * ‖crest r‖) (y : Right) (hy : y.1.re = b) :
    ‖remove true false y (crest (z :: r))‖ ≤ ((1 + 3 * K ^ 2 / g) * x + 4 * K ^ 3 / (g * √g)) * ‖crest (z :: r)‖ := by
  have g0 : 0 < g := by linarith
  have K0 : 0 < K := by linarith
  have s0 : 0 < √g := Real.sqrt_pos.mpr g0
  have ss : √g ^ 2 = g := Real.sq_sqrt g0.le
  let P := ‖crest r‖
  have P0 : 0 < P := crest_ne r
  let σ := 2 * z.1.re
  have hσ : g ≤ σ + 1 ∧ 1 < σ := by simp only [σ]; constructor <;> linarith
  let t := σ / (σ - 1)
  have t0 : 0 < t := div_pos (by linarith) (by linarith)
  have t' : σ / (σ ^ 2 - 1) = t * (σ + 1)⁻¹ := by
    have a : σ - 1 ≠ 0 := by linarith
    have b : σ + 1 ≠ 0 := by linarith
    simp only [t]
    rw [show σ ^ 2 - 1 = (σ - 1) * (σ + 1) by ring]
    field_simp
  have i1 : (σ + 1)⁻¹ ≤ (√g)⁻¹ ^ 2 := by rw [inv_pow, ss]; exact inv_anti₀ g0 hσ.1
  have hu : b ≤ z.bar.1.re := by
    show b ≤ (conj z.1).re
    rw [Complex.conj_re]
    linarith
  obtain ⟨u1, u2, u3⟩ := small z.bar hu
  obtain ⟨y1, y2, y3⟩ := small y hy.ge
  let Λ := ‖gain r z.bar.1‖
  have Λ0 : 0 ≤ Λ := norm_nonneg _
  let Q := ‖crest (z :: r)‖
  have Q0 : 0 ≤ Q := norm_nonneg _
  have Qs : Q ^ 2 = t * (Λ * P) ^ 2 := by
    show ‖create false false z (crest r)‖ ^ 2 = _
    rw [first_sq, mul_pow]
    rfl
  have d : g ≤ ‖z.bar.1 - y.1‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    rw [Complex.sub_re, hy]
    show g ≤ (conj z.1).re - b
    rw [Complex.conj_re]
    linarith
  have d0 : z.bar.1 - y.1 ≠ 0 := fun e => by rw [e, norm_zero] at d; linarith
  have di : ‖(z.bar.1 - y.1)⁻¹‖ ≤ g⁻¹ := by rw [norm_inv]; exact inv_anti₀ g0 d
  have iso : ∀ X Y Z : State, (y.1 - z.bar.1) • X + Y = Z → X = (-(z.bar.1 - y.1)⁻¹) • (Z - Y) := fun X Y Z h => by
    have e : -(z.bar.1 - y.1)⁻¹ * (y.1 - z.bar.1) = 1 := by
      field_simp
      ring
    rw [← h, add_sub_cancel_right, smul_smul, e, one_smul]
  have A : ‖remove false false z.bar (remove true false y (crest r))‖ ≤ (1 + 2 * K ^ 2 / g) * x * (Λ * P) := by
    have o := lower_order z.bar y false false true false (crest r)
    have dz : lower false false z.bar (crest r) = gain r z.bar.1 • crest r := down r z.bar
    have dy : lower false false y (crest r) = gain r y.1 • crest r := down r y
    rw [dz, dy, map_smul, map_smul] at o
    have e : remove false false z.bar (remove true false y (crest r)) = ((1 - (z.bar.1 - y.1)⁻¹) * gain r z.bar.1) • remove true false y (crest r) + ((z.bar.1 - y.1)⁻¹ * gain r y.1) • remove true false z.bar (crest r) := by
      show lower false false z.bar (lower true false y (crest r)) = ((1 - (z.bar.1 - y.1)⁻¹) * gain r z.bar.1) • lower true false y (crest r) + ((z.bar.1 - y.1)⁻¹ * gain r y.1) • lower true false z.bar (crest r)
      refine (iso _ _ _ o).trans ?_
      match_scalars <;> field_simp
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_mul, norm_mul]
    have c1 : ‖1 - (z.bar.1 - y.1)⁻¹‖ ≤ 1 + g⁻¹ := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    calc _ ≤ (1 + g⁻¹) * Λ * (x * P) + g⁻¹ * K * (x * P) := add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right c1 Λ0) (ih y hy.ge) (norm_nonneg _) (by positivity)) (mul_le_mul (mul_le_mul di y1 (norm_nonneg _) (by positivity)) (ih z.bar hu) (norm_nonneg _) (by positivity))
      _ ≤ (1 + g⁻¹) * Λ * (x * P) + g⁻¹ * (K * (K * Λ)) * (x * P) := by
        have : K ≤ K * (K * Λ) := le_mul_of_one_le_right K0.le u2
        gcongr
      _ ≤ (1 + g⁻¹ * K ^ 2) * Λ * (x * P) + g⁻¹ * (K * (K * Λ)) * (x * P) := by
        have : 1 ≤ K ^ 2 := one_le_pow₀ hK
        have : g⁻¹ ≤ g⁻¹ * K ^ 2 := le_mul_of_one_le_right (by positivity) this
        gcongr
      _ = _ := by field_simp; ring
  have B : ‖remove false true z.bar (remove true false y (crest r))‖ ≤ 2 * K ^ 3 / g * (Λ * P) := by
    have o := lower_order z.bar y false true true false (crest r)
    have dz : lower false false z.bar (crest r) = gain r z.bar.1 • crest r := down r z.bar
    have dy : lower false false y (crest r) = gain r y.1 • crest r := down r y
    have lz : lower true true z.bar (crest r) = loss r z.bar.1 • crest r := last r z.bar
    have ly : lower true true y (crest r) = loss r y.1 • crest r := last r y
    have nz : lower false true z.bar (crest r) = 0 := side r z.bar
    rw [dz, dy, nz, map_smul, map_smul, lz, ly, map_zero, smul_zero, zero_add] at o
    have e : remove false true z.bar (remove true false y (crest r)) = ((z.bar.1 - y.1)⁻¹ * (gain r y.1 * loss r z.bar.1 - gain r z.bar.1 * loss r y.1)) • crest r := by
      show lower false true z.bar (lower true false y (crest r)) = ((z.bar.1 - y.1)⁻¹ * (gain r y.1 * loss r z.bar.1 - gain r z.bar.1 * loss r y.1)) • (crest r : State)
      refine (iso _ _ _ o).trans ?_
      module
    rw [e, norm_smul, norm_mul]
    have c : ‖gain r y.1 * loss r z.bar.1 - gain r z.bar.1 * loss r y.1‖ ≤ K * K + K * K := (norm_sub_le _ _).trans (by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul y1 u3 (norm_nonneg _) K0.le) (mul_le_mul u1 y3 (norm_nonneg _) K0.le))
    calc _ ≤ g⁻¹ * (K * K + K * K) * P := mul_le_mul_of_nonneg_right (mul_le_mul di c (norm_nonneg _) (by positivity)) P0.le
      _ ≤ g⁻¹ * (K * K + K * K) * (K * Λ * P) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left P0.le u2) (by positivity)
      _ = _ := by field_simp; ring
  have one : ‖create false false z (remove true false y (crest r))‖ ≤ ((1 + 2 * K ^ 2 / g) * x + 2 * K ^ 3 / g * (√g)⁻¹) * Q := by
    rw [add_mul]
    refine below (by positivity) (by positivity) ?_
    rw [make_sq]
    show t * _ + σ / (σ ^ 2 - 1) * _ ≤ _
    rw [t', mul_pow _ Q, mul_pow _ Q, Qs]
    calc _ ≤ t * ((1 + 2 * K ^ 2 / g) * x * (Λ * P)) ^ 2 + t * (√g)⁻¹ ^ 2 * (2 * K ^ 3 / g * (Λ * P)) ^ 2 := add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) A 2) t0.le) (mul_le_mul (mul_le_mul_of_nonneg_left i1 t0.le) (pow_le_pow_left₀ (norm_nonneg _) B 2) (by positivity) (by positivity))
      _ = _ := by ring
  have two : ‖create true false z (crest r)‖ ≤ (K * x + K ^ 2 * (√g)⁻¹) * Q := by
    rw [add_mul]
    refine below (by positivity) (by positivity) ?_
    rw [make_sq]
    show t * _ + σ / (σ ^ 2 - 1) * ‖remove true true z.bar (crest r)‖ ^ 2 ≤ _
    rw [last, norm_smul, t', mul_pow _ Q, mul_pow _ Q, Qs]
    have v : P ^ 2 ≤ K ^ 2 * (Λ * P) ^ 2 := by
      rw [← mul_pow, ← mul_assoc]
      exact pow_le_pow_left₀ P0.le (le_mul_of_one_le_left P0.le u2) 2
    calc _ ≤ t * (x * P) ^ 2 + t * (√g)⁻¹ ^ 2 * (K * P) ^ 2 := add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ih z.bar hu) 2) t0.le) (mul_le_mul (mul_le_mul_of_nonneg_left i1 t0.le) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right u3 P0.le) 2) (by positivity) (by positivity))
      _ = t * (x ^ 2 + (√g)⁻¹ ^ 2 * K ^ 2) * P ^ 2 := by ring
      _ ≤ t * (x ^ 2 + (√g)⁻¹ ^ 2 * K ^ 2) * (K ^ 2 * (Λ * P) ^ 2) := mul_le_mul_of_nonneg_left v (by positivity)
      _ = _ := by ring
  have three : ‖create false true z (crest r)‖ ≤ (√g)⁻¹ * Q := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [make_sq, side, norm_zero]
    show _ + σ / (σ ^ 2 - 1) * ‖remove false false z.bar (crest r)‖ ^ 2 ≤ _
    rw [down, norm_smul, t', mul_pow _ Q, Qs]
    calc _ = t * (σ + 1)⁻¹ * (Λ * P) ^ 2 := by ring
      _ ≤ t * (√g)⁻¹ ^ 2 * (Λ * P) ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i1 t0.le) (by positivity)
      _ = _ := by ring
  have yz : ∀ e : ℝ, -1 ≤ e → ‖(y.1 + z.1 + e)⁻¹‖ ≤ g⁻¹ := fun e he => by
    rw [norm_inv]
    refine inv_anti₀ g0 (le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
    rw [Complex.add_re, Complex.add_re, Complex.ofReal_re]
    linarith
  have k1 : ‖gain r y.1 / (y.1 + z.1 - 1)‖ ≤ K * g⁻¹ := by
    rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul y1 (by simpa [sub_eq_add_neg] using yz (-1) le_rfl) (norm_nonneg _) K0.le
  have k2 : ‖loss r y.1 / (y.1 + z.1 + 1)‖ ≤ K * g⁻¹ := by
    rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul y3 (by simpa using yz 1 (by norm_num)) (norm_nonneg _) K0.le
  rw [show crest (z :: r) = create false false z (crest r) from rfl, cross_step]
  refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
  rw [norm_smul, norm_smul]
  show _ ≤ ((1 + 3 * K ^ 2 / g) * x + 4 * K ^ 3 / (g * √g)) * Q
  calc _ ≤ ((1 + 2 * K ^ 2 / g) * x + 2 * K ^ 3 / g * (√g)⁻¹) * Q + K * g⁻¹ * ((K * x + K ^ 2 * (√g)⁻¹) * Q) + K * g⁻¹ * ((√g)⁻¹ * Q) :=
        add_le_add (add_le_add one (mul_le_mul k1 two (norm_nonneg _) (by positivity))) (mul_le_mul k2 three (norm_nonneg _) (by positivity))
    _ ≤ ((1 + 2 * K ^ 2 / g) * x + 2 * K ^ 3 / g * (√g)⁻¹) * Q + K * g⁻¹ * ((K * x + K ^ 2 * (√g)⁻¹) * Q) + K ^ 3 * g⁻¹ * ((√g)⁻¹ * Q) := by
        have : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
        gcongr
    _ = _ := by field_simp; ring

/-- **The unwanted part stays small** when many waves are added. -/
theorem cross {b g K : ℝ} (hb : 1 ≤ b) (hg : 1 ≤ g) (N : ℕ) (hK : (1 + g⁻¹) ^ N ≤ K) (r : List Right) (hr : r.length ≤ N) (far : ∀ z ∈ r, b + g ≤ z.1.re) (y : Right) (hy : b ≤ y.1.re) :
    ‖remove true false y (crest r)‖ ≤ r.length * (4 * K ^ 3 / (g * √g)) * (1 + 3 * K ^ 2 / g) ^ r.length * ‖crest r‖ := by
  have g0 : 0 < g := by linarith
  have o : 1 ≤ 1 + g⁻¹ := by linarith [inv_pos.mpr g0]
  have K1 : 1 ≤ K := (one_le_pow₀ o).trans hK
  induction r generalizing y with
  | nil =>
    have : remove true false y (crest []) = 0 := (lower_vac true false y).trans (if_neg (by decide))
    rw [this, norm_zero]
    simp
  | cons z r ih =>
    rw [List.length_cons] at hr ⊢
    have f' : ∀ w ∈ r, b + g ≤ w.1.re := fun w hw => far w (List.mem_cons_of_mem _ hw)
    let β := 4 * K ^ 3 / (g * √g)
    have β0 : 0 ≤ β := by positivity
    let α := 3 * K ^ 2 / g
    have α0 : 0 ≤ α := by positivity
    refine from_line _ hb (fun w hw => ?_) y hy
    refine (step hb hg K1 (x := r.length * β * (1 + α) ^ r.length) (by positivity) z r (far z List.mem_cons_self) (fun y hy => ?_) (fun y hy => ih (by omega) f' y hy) w hw).trans ?_
    · obtain ⟨a, b, c⟩ := factors_small hb hg r f' y hy
      have k : (1 + g⁻¹) ^ r.length ≤ K := (pow_le_pow_right₀ o (by omega)).trans hK
      exact ⟨a.trans k, b.trans (mul_le_mul_of_nonneg_right k (norm_nonneg _)), c.trans k⟩
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      show (1 + α) * (r.length * β * (1 + α) ^ r.length) + β ≤ ((r.length + 1 : ℕ) : ℝ) * β * (1 + α) ^ (r.length + 1)
      have : 1 ≤ (1 + α) ^ (r.length + 1) := one_le_pow₀ (by linarith)
      have : β ≤ β * (1 + α) ^ (r.length + 1) := le_mul_of_one_le_right β0 this
      calc _ ≤ (1 + α) * (r.length * β * (1 + α) ^ r.length) + β * (1 + α) ^ (r.length + 1) := by linarith
        _ = _ := by push_cast; ring

section
variable {c ε g K : ℝ} {f : ℂ → ℂ} {D : ℝ → ℝ} {r : List Right}

/-- **What `M^{12}` leaves behind a haze** is short. -/
theorem mist_small (e0 : 0 ≤ ε) (hb : 1 ≤ c * ε) (hg : 1 < g) (hK : (1 + (g - 1)⁻¹) ^ r.length ≤ K) (far : ∀ z ∈ r, c * ε + g ≤ z.1.re) (Di : Integrable D) (low : ∀ x y : ℝ, 0 ≤ y → y ≤ ε → ‖f (x + y * Complex.I)‖ ≤ D x) :
    ‖mist true f c ε r‖ ≤ (∫ x, D x) * (K * ((2 * (r.length * (4 * K ^ 3 / (g * √g)) * (1 + 3 * K ^ 2 / g) ^ r.length) + K * (√(c * ε))⁻¹) * ‖crest r‖)) := by
  have g1 : 0 < g - 1 := by linarith
  have g0 : 0 < g := by linarith
  have inv : g⁻¹ ≤ (g - 1)⁻¹ := inv_anti₀ g1 (by linarith)
  have K0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hK' : (1 + g⁻¹) ^ r.length ≤ K := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans hK
  let x := r.length * (4 * K ^ 3 / (g * √g)) * (1 + 3 * K ^ 2 / g) ^ r.length
  have x0 : 0 ≤ x := by positivity
  obtain ⟨-, gb⟩ := gain_smooth g1 r (ε := c * ε) fun z hz => by linarith [far z hz]
  rw [mist, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (g := fun t => D t * (K * ((2 * x + K * (√(c * ε))⁻¹) * ‖crest r‖))) (Di.mul_const _) (Eventually.of_forall fun t => ?_)
  have rz : (-(c * (t + ε * Complex.I) * Complex.I)).re = c * ε := by rw [Complex.neg_re, turn_re, line_im, neg_neg]
  have h : 1 / 2 < (-(c * (t + ε * Complex.I) * Complex.I)).re := by rw [rz]; linarith
  let Y : Right := ⟨_, h⟩
  have hY : Y.1.re = c * ε := rz
  have hY' : c * ε ≤ Y.bar.1.re := by
    show c * ε ≤ (conj Y.1).re
    rw [Complex.conj_re, hY]
  have size : ‖create true false Y (crest r)‖ ≤ (2 * x + K * (√(c * ε))⁻¹) * ‖crest r‖ := by
    rw [add_mul]
    refine below (by positivity) (by positivity) ?_
    have a := cross hb hg.le r.length hK' r le_rfl far Y.bar hY'
    have b := ((factors_small hb hg.le r far Y.bar hY').2.2).trans hK'
    rw [make_sq, hY]
    show _ + _ * ‖remove true true Y.bar (crest r)‖ ^ 2 ≤ _
    rw [last, norm_smul]
    have q1 : 2 * (c * ε) / (2 * (c * ε) - 1) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    have q2 : 2 * (c * ε) / ((2 * (c * ε)) ^ 2 - 1) ≤ (√(c * ε))⁻¹ ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (by linarith), div_le_iff₀ (by nlinarith), ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
      nlinarith
    calc _ ≤ 4 * (x * ‖crest r‖) ^ 2 + (√(c * ε))⁻¹ ^ 2 * (K * ‖crest r‖) ^ 2 := add_le_add (mul_le_mul q1 (pow_le_pow_left₀ (norm_nonneg _) a 2) (by positivity) (by norm_num))
          (mul_le_mul q2 (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right b (norm_nonneg _)) 2) (by positivity) (by positivity))
      _ = _ := by ring
  have d0 := (norm_nonneg _).trans (low t ε e0 le_rfl)
  rw [norm_smul, norm_mul, sways_eq true r h, into.norm_map, mul_assoc]
  exact mul_le_mul (low t ε e0 le_rfl) (mul_le_mul ((gb _ (by rw [turn_re, line_im])).trans hK) size (norm_nonneg _) K0.le) (by positivity) d0
end

/-- **There is no twist at large scales.** In the state with many waves that gives the curved spacetime, the entry `M^{12}` goes to zero when the scale grows, behind every smooth haze. -/
theorem no_twist (L : List (ℂ × ℝ)) {ξ δ : ℝ} (d0 : 0 < δ) (dξ : δ < ξ) (hL : ∀ p ∈ L, ξ ≤ p.1.re ∧ 0 ≤ p.2) {f : ℂ → ℂ} {D : ℝ → ℝ} (smooth : DifferentiableOn ℂ f {ζ | 0 ≤ ζ.im ∧ ζ.im ≤ δ}) (Di : Integrable D) (Dz : ∀ s : ℕ → ℝ, (∀ n, |s n| = n) → Tendsto (fun n => D (s n)) atTop (𝓝 0))
    (low : ∀ x y : ℝ, 0 ≤ y → y ≤ δ → ‖f (x + y * Complex.I)‖ ≤ D x) {η : ℝ} (η0 : 0 < η) :
    ∀ᶠ c : ℝ in atTop, ∃ deep : crest (waves c L) ∈ Deep (1 / 2), ∃ Φ : Space, (∀ u : Deep (1 / 2), ⟪into u.1, Φ⟫_ℂ = ∫ τ : ℝ, f τ * metric (c * τ) true false u ⟨crest (waves c L), deep⟩) ∧ ‖Φ‖ ≤ η * ‖crest (waves c L)‖ := by
  have hL' : ∀ p ∈ L, 0 ≤ p.2 := fun p hp => (hL p hp).2
  let N := (L.map Prod.snd).sum
  have N0 : 0 ≤ N := count_nonneg L hL'
  have g0 : 0 < ξ - δ := by linarith
  let K := Real.exp (2 * N / (ξ - δ))
  have K0 : 0 < K := Real.exp_pos _
  let E := Real.exp (N * (3 * K ^ 2 / (ξ - δ)))
  have fD : ∀ x : ℝ, ‖f x‖ ≤ D x := fun x => by simpa using low x 0 le_rfl d0.le
  have I0 : 0 ≤ ∫ x, D x := integral_nonneg fun x => (norm_nonneg _).trans (fD x)
  have root : ∀ a : ℝ, 0 < a → Tendsto (fun c : ℝ => (√(c * a))⁻¹) atTop (𝓝 0) := fun a ha => by
    have r : Tendsto Real.sqrt atTop atTop := tendsto_atTop_atTop.mpr fun b => ⟨b ^ 2, fun a h => Real.le_sqrt_of_sq_le h⟩
    exact tendsto_inv_atTop_zero.comp (r.comp (tendsto_id.atTop_mul_const ha))
  have goes : Tendsto (fun c : ℝ => (∫ x, D x) * (K * (2 * (N * (4 * K ^ 3 / (ξ - δ)) * E * (√(c * (ξ - δ)))⁻¹) + K * (√(c * δ))⁻¹))) atTop (𝓝 0) := by
    simpa using (((((root _ g0).const_mul (N * (4 * K ^ 3 / (ξ - δ)) * E)).const_mul 2).add ((root _ d0).const_mul K)).const_mul K).const_mul (∫ x, D x)
  filter_upwards [eventually_ge_atTop (2 / (ξ - δ)), eventually_gt_atTop 0, eventually_ge_atTop (1 / δ), goes.eventually_lt_const η0] with c hc c0 hδ h1
  obtain ⟨p0, p1⟩ := even_bound L g0 hL' hc c0
  have b1 : 1 ≤ c * δ := by rwa [div_le_iff₀ d0] at hδ
  have far : ∀ z ∈ waves c L, c * δ + c * (ξ - δ) ≤ z.1.re := fun z hz => by
    have := waves_far c0 L (fun p hp => (hL p hp).1) z hz
    linarith
  have far' : ∀ z ∈ waves c L, 3 / 2 < z.1.re := fun z hz => by linarith [far z hz]
  refine ⟨crest_damped _ far', mist true f c δ (waves c L), mist_sees true c0 d0.le (by linarith) p0 (fun z hz => by linarith [far z hz]) far' smooth Di Dz low, ?_⟩
  refine (mist_small d0.le b1 (by linarith) p1 far Di low).trans ?_
  have n := waves_length c0 L hL'
  have g1 : 0 < c * (ξ - δ) := by positivity
  have s0 : 0 < √(c * (ξ - δ)) := Real.sqrt_pos.mpr g1
  have grow : (1 + 3 * K ^ 2 / (c * (ξ - δ))) ^ (waves c L).length ≤ E := by
    calc _ ≤ Real.exp (3 * K ^ 2 / (c * (ξ - δ))) ^ (waves c L).length := pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
      _ = Real.exp ((waves c L).length * (3 * K ^ 2 / (c * (ξ - δ)))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (N * c * (3 * K ^ 2 / (c * (ξ - δ)))) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right n (by positivity))
      _ = E := by congr 1; field_simp
  have total : ((waves c L).length : ℝ) * (4 * K ^ 3 / (c * (ξ - δ) * √(c * (ξ - δ)))) * (1 + 3 * K ^ 2 / (c * (ξ - δ))) ^ (waves c L).length ≤ N * (4 * K ^ 3 / (ξ - δ)) * E * (√(c * (ξ - δ)))⁻¹ := by
    calc _ ≤ (N * c) * (4 * K ^ 3 / (c * (ξ - δ) * √(c * (ξ - δ)))) * E := mul_le_mul (mul_le_mul_of_nonneg_right n (by positivity)) grow (by positivity) (by positivity)
      _ = _ := by field_simp
  calc _ ≤ (∫ x, D x) * (K * ((2 * (N * (4 * K ^ 3 / (ξ - δ)) * E * (√(c * (ξ - δ)))⁻¹) + K * (√(c * δ))⁻¹) * ‖crest (waves c L)‖)) := by gcongr
    _ = (∫ x, D x) * (K * (2 * (N * (4 * K ^ 3 / (ξ - δ)) * E * (√(c * (ξ - δ)))⁻¹) + K * (√(c * δ))⁻¹)) * ‖crest (waves c L)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)

#print axioms lower_order
#print axioms make_sq
#print axioms cross_step
#print axioms from_line
#print axioms factors_small
#print axioms below
#print axioms step
#print axioms cross
#print axioms mist_small
#print axioms no_twist
end Crossed
