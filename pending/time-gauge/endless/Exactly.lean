import Spent

/- Infinitely many waves, and any solution. The matter settles into exact turning with
   one time in the growing part of the universe, and with the same time backwards in the shrinking part. -/
namespace Exactly
open Filter Topology Complex Quiet Crowd Entry Ahead Matter Toll Endless Sea Spent Regardless

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {w : Sky} {h p : ℕ → Module.End ℂ F} {H C : F →L[ℂ] F} {x y : ℝ → F} {o : ℕ}

/-- **All solutions stay bounded, with their rates.** -/
theorem calm (st : ∀ N, Stage h p H N) (so : ∀ N, Solves w h p H o N x y fun _ => 0) (ho : w.S o = w.S 0) (s1 : Summable w.first) (light : ∑' j, w.first j + w.b₃ (w.S 0) * ‖H‖ ≤ 1 / 2)
    (all : Tendsto w.S atTop atTop) : ∃ X, ∀ t, w.S 0 ≤ t → ‖x t‖ ≤ X ∧ ‖y t‖ ≤ X := by
  set B := Real.exp (∑' j, drag w j + loseH w ‖H‖ 0 2 (w.S 0)) * Real.sqrt (gap w h p H (fun _ => (0 : F)) x y o (w.S 0)) with hB
  have B0 : 0 ≤ B := by positivity
  refine ⟨2 * B, fun t ht => ?_⟩
  obtain ⟨N, hN, oN⟩ := ((all.eventually_ge_atTop t).and (eventually_gt_atTop o)).exists
  obtain ⟨n, on, hn, h'⟩ := later w.mono ho oN ⟨ht, hN⟩
  have l : ∑ j ∈ Finset.range N, w.first j + w.b₃ (w.S 0) * ‖H‖ ≤ 1 / 2 := (add_le_add (s1.sum_le_tsum _ fun j _ => first_nonneg j) le_rfl).trans light
  have m := stays (st N) (rest_zero (w := w) (h := h) (p := p) (H := H) (N := N)) (so N) ho (A := 0) (m := 2) le_rfl one_lt_two (fun s _ => by simp) l n on hn t h'
  rw [norm_zero, zero_mul, add_zero] at m
  have u := (used_le (w := w) (H := H) (A := 0) (m := 2) le_rfl one_lt_two hn (s0_of h'.1)).trans (add_le_add ((drag_sum s1).sum_le_tsum (Finset.range N) fun j _ => drag_nonneg j) le_rfl)
  have k : Real.sqrt (gap w h p H (fun _ => (0 : F)) x y n t) ≤ B := m.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr u) (Real.sqrt_nonneg _))
  have low := load_low (st N) hn (fun s => x s - wave w (fun _ => (0 : F)) s) h'.1 (light_at (norm_nonneg H) l hn h'.1)
  have k2 : gap w h p H (fun _ => (0 : F)) x y n t ≤ B ^ 2 := Real.sqrt_le_left B0 |>.mp k
  simp only [gap, Stays.total, wave, rate, smul_zero, map_zero, add_zero, sub_zero] at k2 low
  constructor
  · exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖y t‖]) (by positivity)
  · exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖x t‖]) (by positivity)
where le_of_sq_le_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (b0 : 0 ≤ b) : a ≤ b := le_of_abs_le (abs_le_of_sq_le_sq h b0)

/-- What the waves have used up. A wave counts from its entry on. -/
noncomputable def ramp (w : Sky) (s : ℝ) : ℝ := ∑' j, (drag w j - lose w j (max s (w.S j)))

theorem ramp_is {n : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (w.S n) (w.S (n + 1))) : ramp w s = ∑ j ∈ Finset.range (n + 1), (drag w j - lose w j s) := by
  rw [ramp, tsum_eq_sum (s := Finset.range (n + 1)) fun j hj => ?_]
  · exact Finset.sum_congr rfl fun j hj => by rw [max_eq_left ((w.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hs.1)]
  · have nj : n + 1 ≤ j := by simpa using hj
    rw [max_eq_right (hs.2.trans (w.mono nj)), lose_entry, sub_self]

theorem ramp_moves {n : ℕ} {s : ℝ} (hs : s ∈ Set.Ioo (w.S n) (w.S (n + 1))) : HasDerivAt (ramp w) ((2 * w.q + 2) / s * bars w n s) s := by
  have s0 : 0 < s := Sky.late hs.1.le
  have ev : ramp w =ᶠ[𝓝 s] fun s => ∑ j ∈ Finset.range (n + 1), (drag w j - lose w j s) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht using ramp_is ⟨ht.1.le, ht.2.le⟩
  refine HasDerivAt.congr_of_eventuallyEq ?_ ev
  refine (HasDerivAt.fun_sum fun j _ => (lose_moves (w := w) j s0).const_sub (drag w j)).congr_deriv ?_
  rw [bars, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => neg_neg _

theorem ramp_cont (n : ℕ) : ContinuousOn (ramp w) (Set.Icc (w.S n) (w.S (n + 1))) := by
  refine ContinuousOn.congr (f := fun s => ∑ j ∈ Finset.range (n + 1), (drag w j - lose w j s)) (continuousOn_finset_sum _ fun j _ => ?_) fun s hs => ramp_is hs
  exact continuousOn_const.sub fun s hs => (lose_moves (w := w) j (Sky.late hs.1)).continuousAt.continuousWithinAt

theorem ramp_le (s1 : Summable w.first) {n : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (w.S n) (w.S (n + 1))) : ramp w s ≤ ∑' j, drag w j := by
  rw [ramp_is hs]
  exact (Finset.sum_le_sum fun j _ => by linarith [lose_nonneg (w := w) (j := j) (Sky.late hs.1)]).trans ((drag_sum s1).sum_le_tsum _ fun j _ => drag_nonneg j)

/-- What the matter leaves over at second order. -/
noncomputable def tail (w : Sky) (s : ℝ) : ℝ := 1 / (2 * w.k ^ 3 * (3 * w.q - 1)) * s ^ (-(3 * w.q - 1))

theorem tail_moves {s : ℝ} (s0 : 0 < s) : HasDerivAt (tail w) (-(w.pace s * w.b₃ s / 2 * w.b₃ s)) s := by
  have k0 := w.k0
  have q0 : 0 < 3 * w.q - 1 := by have := Sky.q0 (w := w); linarith
  refine (Sky.fall s0).congr_deriv ?_
  have e : s ^ (-(3 * w.q - 1)) = s ^ w.q * s ^ (-2 * w.q) * s ^ (-2 * w.q) * s := by
    rw [← Real.rpow_add s0, ← Real.rpow_add s0]
    nth_rewrite 3 [← Real.rpow_one s]
    rw [← Real.rpow_add s0]; congr 1; ring
  rw [e, Sky.pace, Sky.b₃]
  field_simp

/-- The energy of a solution. -/
noncomputable def whole (w : Sky) (h p : ℕ → Module.End ℂ F) (H : F →L[ℂ] F) (x y : ℝ → F) (s : ℝ) : ℝ :=
  (energy (ContinuousLinearMap.id ℂ F) H w.b₃ (sea w h p (ContinuousLinearMap.id ℂ F) x) x y s).re

theorem of_one (N : ℕ) : Of h p N (ContinuousLinearMap.id ℂ F) := fun _ _ => ⟨Commute.one_left _, Commute.one_left _⟩

theorem whole_moves (st : ∀ N, Stage h p H N) (so : ∀ N, Solves w h p H o N x y fun _ => 0) {n : ℕ} (on : o ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo (w.S n) (w.S (n + 1))) :
    HasDerivAt (whole w h p H x y) ((fades w h p (ContinuousLinearMap.id ℂ F) x n s).re + -2 * w.q * w.b₃ s / s * (inner ℂ (x s) (H (x s))).re) s := by
  have e : ∀ x, H ((ContinuousLinearMap.id ℂ F) x) - (ContinuousLinearMap.id ℂ F) (H x) = ((0 : ℝ) : ℂ) • (ContinuousLinearMap.id ℂ F) x := fun x => by simp
  have a := moves st so of_one e 1 (by norm_num) on hs
  have b := moves st so of_one e (-1) (by norm_num) on hs
  have c := reCLM.hasFDerivAt.comp_hasDerivAt s ((a.add b).const_mul (1 / 2 : ℂ))
  have eq : whole w h p H x y = fun s => reCLM (1 / 2 * (Regardless.part 1 (ContinuousLinearMap.id ℂ F) H 0 w.b₃ (sea w h p (ContinuousLinearMap.id ℂ F) x) x y s + Regardless.part (-1) (ContinuousLinearMap.id ℂ F) H 0 w.b₃ (sea w h p (ContinuousLinearMap.id ℂ F) x) x y s)) := by
    funext t
    rw [whole, reCLM_apply]; congr 1
    simp only [Regardless.part, zero_mul, zero_div, ofReal_zero, ofReal_one, ofReal_neg]; ring
  rw [eq]
  refine c.congr_deriv ?_
  rw [reCLM_apply, ← re_ofReal_mul, ← add_re]; congr 1
  simp only [Regardless.off, zero_mul, zero_div, mul_zero, ofReal_zero, ofReal_one, ofReal_neg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ContinuousLinearMap.id_apply]
  ring

theorem part_cont (st : ∀ N, Stage h p H N) (so : ∀ N, Solves w h p H o N x y fun _ => 0) (hC : ∀ N, Of h p N C) (σ ν : ℝ) {n : ℕ} (on : o ≤ n) :
    ContinuousOn (Regardless.part σ C H ν w.b₃ (sea w h p C x) x y) (Set.Icc (w.S n) (w.S (n + 1))) := by
  have sub : Set.Icc (w.S n) (w.S (n + 1)) ⊆ Set.Ici (w.S 0) := fun s hs => (w.mono (Nat.zero_le n)).trans hs.1
  have cx := (so 0).cx.mono sub
  have cy := (so 0).cy.mono sub
  have cb : ContinuousOn w.b₃ (Set.Icc (w.S n) (w.S (n + 1))) := fun s hs => (b₃_moves (Sky.late hs.1)).continuousAt.continuousWithinAt
  have c : ∀ a : ℝ, ContinuousOn (fun s => ((ν * w.b₃ s / a : ℝ) : ℂ)) (Set.Icc (w.S n) (w.S (n + 1))) := fun a => continuous_ofReal.comp_continuousOn ((continuousOn_const.mul cb).div_const a)
  have f : ∀ {u v : ℝ → F}, ContinuousOn u (Set.Icc (w.S n) (w.S (n + 1))) → ContinuousOn v (Set.Icc (w.S n) (w.S (n + 1))) → ContinuousOn (fun s => inner ℂ (u s) (C (v s))) (Set.Icc (w.S n) (w.S (n + 1))) :=
    fun hu hv => hu.inner (C.continuous.comp_continuousOn hv)
  have en := (((f cy cy).add (f cx cx)).add (sea_cont st so hC on)).add ((continuous_ofReal.comp_continuousOn cb).mul (f cx (H.continuous.comp_continuousOn cx)))
  exact (en.add ((c 2).mul (f cx cx))).add (continuousOn_const.mul (((f cx cy).sub (f cy cx)).add ((c 4).mul ((f cx cy).add (f cy cx)))))

theorem whole_nonneg (st : ∀ N, Stage h p H N) (so : ∀ N, Solves w h p H o N x y fun _ => 0) (s1 : Summable w.first) (light : ∑' j, w.first j + w.b₃ (w.S 0) * ‖H‖ ≤ 1 / 2)
    {n : ℕ} (on : o ≤ n) {s : ℝ} (hs : s ∈ Set.Icc (w.S n) (w.S (n + 1))) : 0 ≤ whole w h p H x y s := by
  have l : ∑ j ∈ Finset.range (n + 1), w.first j + w.b₃ (w.S 0) * ‖H‖ ≤ 1 / 2 := (add_le_add (s1.sum_le_tsum _ fun j _ => first_nonneg j) le_rfl).trans light
  have low := load_low (st (n + 1)) n.lt_succ_self x hs.1 (light_at (norm_nonneg H) l n.lt_succ_self hs.1)
  have e : whole w h p H x y s = ‖y s‖ ^ 2 + ‖x s‖ ^ 2 + load w h p H n x s := by
    rw [whole, energy, sea_is st so of_one on hs, load, full_is, inner_add_right, inner_sum, inner_smul_right, add_re, add_re, add_re, add_re, ← self_re, ← self_re, add_assoc]; rfl
  rw [e]
  nlinarith [sq_nonneg ‖y s‖, sq_nonneg ‖x s‖]

/-- The bound for what can disturb the time up to the size s. -/
noncomputable def heap (w : Sky) (h p : ℕ → Module.End ℂ F) (H C : F →L[ℂ] F) (x y : ℝ → F) (X ν s : ℝ) : ℝ :=
  ‖C‖ * ((2 * w.q + 2 + |ν| / w.k) * (-(whole w h p H x y s) / (2 * w.q - w.r) + X ^ 2 * ((1 / (2 * w.q - w.r) + 1 / (2 * w.q + 2)) * ramp w s - ‖H‖ / (2 * w.q - w.r) * w.b₃ s))
    - X ^ 2 * ((|ν| + ‖H‖) * w.b₃ s + (2 * |ν| * ‖H‖ + 3 / 2 * ν ^ 2) * tail w s))

/-- Between two entries the time is disturbed by no more than this. -/
theorem off_heap (st : ∀ N, Stage h p H N) (so : ∀ N, Solves w h p H o N x y fun _ => 0) (hC : ∀ N, Of h p N C) (q1 : 1 ≤ w.q) {X σ ν : ℝ} (hσ : |σ| = 1)
    {n : ℕ} (on : o ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo (w.S n) (w.S (n + 1))) (hx : ‖x s‖ ≤ X) (hy : ‖y s‖ ≤ X) :
    ∃ G', HasDerivAt (heap w h p H C x y X ν) G' s ∧ ‖Regardless.off σ C H ν (w.pace s) (w.b₃ s) (-2 * w.q * w.b₃ s / s) (sea w h p C x s) (fades w h p C x n s) x y s‖ ≤ G' := by
  have s0 : 0 < s := Sky.late hs.1.le
  have s1 : 1 ≤ s := (Sky.S1 (w := w) n).trans hs.1.le
  have k0 := w.k0
  have q0 : 0 < w.q := by linarith
  have r0 := w.r0
  have γ := Sky.γ0 (w := w)
  have b := (Sky.b_pos (w := w) s0).2.2
  have P := pace_pos (w := w) s0
  have X0 : 0 ≤ X := (norm_nonneg _).trans hx
  have c' : s ∈ Set.Icc (w.S n) (w.S (n + 1)) := ⟨hs.1.le, hs.2.le⟩
  set W := lively w h p x n s with hW
  set B := bars w n s with hB
  have B0 : 0 ≤ B := Finset.sum_nonneg fun j _ => bar_nonneg s0
  have W0 : 0 ≤ W := Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg (Sky.b_pos s0).1 (sq_nonneg _)) (mul_nonneg (Sky.β_pos s0 j) (sq_nonneg _))
  set b' := 2 * w.q * w.b₃ s / s with hb'
  have b0' : 0 ≤ b' := by positivity
  have hb'' : -2 * w.q * w.b₃ s / s = -b' := by rw [hb']; ring
  set D := (fades w h p (ContinuousLinearMap.id ℂ F) x n s).re + -2 * w.q * w.b₃ s / s * (inner ℂ (x s) (H (x s))).re with hD
  have x2 : ‖x s‖ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  refine ⟨_, (((((((whole_moves st so on hs).neg.div_const (2 * w.q - w.r)).add ((((ramp_moves hs).const_mul (1 / (2 * w.q - w.r) + 1 / (2 * w.q + 2))).sub ((b₃_moves (w := w) s0).const_mul (‖H‖ / (2 * w.q - w.r)))).const_mul (X ^ 2)))).const_mul (2 * w.q + 2 + |ν| / w.k)).sub
    ((((b₃_moves (w := w) s0).const_mul (|ν| + ‖H‖)).add ((tail_moves (w := w) s0).const_mul (2 * |ν| * ‖H‖ + 3 / 2 * ν ^ 2))).const_mul (X ^ 2))).const_mul ‖C‖), ?_⟩
  rw [← hB, ← hD, hb'']
  -- the time runs slower than the logarithm of the size
  have slow : w.pace s * w.b₃ s / 2 ≤ 1 / (2 * w.k) / s := by
    have e : w.pace s * w.b₃ s / 2 = 1 / (2 * w.k) * s ^ (-w.q) := by
      rw [Sky.pace, Sky.b₃, show w.k * s ^ w.q * (1 / w.k ^ 2 * s ^ (-2 * w.q)) / 2 = 1 / (2 * w.k) * (s ^ w.q * s ^ (-2 * w.q)) by field_simp, ← Real.rpow_add s0]
      ring_nf
    rw [e, div_eq_mul_inv (1 / (2 * w.k)) s, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le s1 (by linarith)) (by positivity)
  have down : (2 * w.q - w.r) / s * W ≤ -D + (2 * w.q + 2) / s * B * X ^ 2 + b' * ‖H‖ * X ^ 2 := by
    have d1 := fades_down (x := x) st hs.1.le
    have d2 := (abs_le.mp (matter_abs (H := H) (x s))).1
    have d3 := mul_le_mul_of_nonneg_left d2 b0'
    have d4 := mul_le_mul_of_nonneg_left x2 (by positivity : 0 ≤ (2 * w.q + 2) / s * B)
    have d5 := mul_le_mul_of_nonneg_left x2 (by positivity : 0 ≤ b' * ‖H‖)
    rw [hD, hb'']
    nlinarith
  have W1 : 1 / s * W ≤ (-D + (2 * w.q + 2) / s * B * X ^ 2 + b' * ‖H‖ * X ^ 2) / (2 * w.q - w.r) := by
    rw [le_div_iff₀ γ]
    calc 1 / s * W * (2 * w.q - w.r) = (2 * w.q - w.r) / s * W := by ring
      _ ≤ _ := down
  have k1 : ‖sea w h p C x s‖ ≤ ‖C‖ * (W + B * X ^ 2) := (sea_le st so hC on c').trans (by gcongr)
  have k2 : ‖fades w h p C x n s‖ ≤ ‖C‖ * ((2 * w.q + 2) / s * (W + B * X ^ 2)) := (fades_le st hC hs.1.le).trans (by gcongr)
  refine (off_le (C := C) (H := H) hσ P.le b hx hy).trans ?_
  rw [abs_neg, abs_of_nonneg b0']
  have main : ‖fades w h p C x n s‖ + 2 * |ν| * (w.pace s * w.b₃ s / 2) * ‖sea w h p C x s‖ ≤ ‖C‖ * ((2 * w.q + 2 + |ν| / w.k) * (1 / s * W + 1 / s * (B * X ^ 2))) := by
    calc _ ≤ ‖C‖ * ((2 * w.q + 2) / s * (W + B * X ^ 2)) + 2 * |ν| * (1 / (2 * w.k) / s) * (‖C‖ * (W + B * X ^ 2)) := by gcongr
      _ = _ := by field_simp
  have c0 : 0 ≤ 2 * w.q + 2 + |ν| / w.k := by positivity
  have main2 : ‖C‖ * ((2 * w.q + 2 + |ν| / w.k) * (1 / s * W + 1 / s * (B * X ^ 2))) ≤
      ‖C‖ * ((2 * w.q + 2 + |ν| / w.k) * ((-D + (2 * w.q + 2) / s * B * X ^ 2 + b' * ‖H‖ * X ^ 2) / (2 * w.q - w.r) + 1 / s * (B * X ^ 2))) := by gcongr
  refine (add_le_add (main.trans main2) le_rfl).trans (le_of_eq ?_)
  generalize hγ : 2 * w.q - w.r = g at γ
  have q2 : 2 * w.q + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **Exact time with infinitely many waves, for every solution.** Let the shares of the waves at
    their entries add up to a finite number. Then for every solution of the constraint and
    every quantity C of the matter that changes its energy by ν, the growing part of C (σ = 1)
    turns with exp(iντ) in the end, and the shrinking part (σ = -1) with exp(-iντ). The
    time τ is the same for all solutions, and does not contain the waves. -/
theorem exactly (st : ∀ N, Stage h p H N) (so : ∀ N, Solves w h p H o N x y fun _ => 0) (ho : w.S o = w.S 0) (hC : ∀ N, Of h p N C) (q1 : 1 ≤ w.q)
    (s1 : Summable w.first) (light : ∑' j, w.first j + w.b₃ (w.S 0) * ‖H‖ ≤ 1 / 2) (all : Tendsto w.S atTop atTop)
    {ν : ℝ} (e : ∀ x, H (C x) - C (H x) = (ν : ℂ) • C x) {σ : ℝ} (hσ : |σ| = 1) :
    ∃ L, Tendsto (fun s => exp (-(σ * I * ν * ((time w s : ℝ) : ℂ))) * (energy C H w.b₃ (sea w h p C x) x y s + σ * I * weight C x y s)) atTop (𝓝 L) := by
  obtain ⟨X, hX⟩ := calm st so ho s1 light all
  have σ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  set f : ℝ → ℂ := fun s => exp (-(σ * I * ν * ((time w s : ℝ) : ℂ))) * Regardless.part σ C H ν w.b₃ (sea w h p C x) x y s with hf
  have unit : ∀ s, ‖exp (-(σ * I * ν * ((time w s : ℝ) : ℂ)))‖ = 1 := fun s => by
    rw [show -((σ : ℂ) * I * ν * ((time w s : ℝ) : ℂ)) = ((-(σ * ν * time w s) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  -- between two entries
  have near : ∀ n, o ≤ n → ∀ a b, w.S n ≤ a → a ≤ b → b ≤ w.S (n + 1) → ‖f b - f a‖ ≤ heap w h p H C x y X ν b - heap w h p H C x y X ν a := fun n on a b ha hab hb => by
    have sub : Set.Icc a b ⊆ Set.Icc (w.S n) (w.S (n + 1)) := Set.Icc_subset_Icc ha hb
    have cb : ContinuousOn w.b₃ (Set.Icc (w.S n) (w.S (n + 1))) := fun s hs => (b₃_moves (Sky.late hs.1)).continuousAt.continuousWithinAt
    have ct : ContinuousOn (tail w) (Set.Icc (w.S n) (w.S (n + 1))) := fun s hs => (tail_moves (Sky.late hs.1)).continuousAt.continuousWithinAt
    have cτ : ContinuousOn (time w) (Set.Icc (w.S n) (w.S (n + 1))) := fun s hs => (time_moves (Sky.late hs.1)).continuousAt.continuousWithinAt
    have cw : ContinuousOn (whole w h p H x y) (Set.Icc (w.S n) (w.S (n + 1))) := by
      have c1 := part_cont st so of_one 0 0 on
      have : whole w h p H x y = fun s => (Regardless.part 0 (ContinuousLinearMap.id ℂ F) H 0 w.b₃ (sea w h p (ContinuousLinearMap.id ℂ F) x) x y s).re := by
        funext t; simp [whole, Regardless.part]
      rw [this]; exact continuous_re.comp_continuousOn c1
    have cf : ContinuousOn f (Set.Icc (w.S n) (w.S (n + 1))) := (continuous_exp.comp_continuousOn (continuousOn_const.mul (continuous_ofReal.comp_continuousOn cτ)).neg).mul (part_cont st so hC σ ν on)
    have cG : ContinuousOn (heap w h p H C x y X ν) (Set.Icc (w.S n) (w.S (n + 1))) := by
      have cr := ramp_cont (w := w) n
      unfold heap
      fun_prop
    have ins : ∀ s ∈ Set.Ioo a b, s ∈ Set.Ioo (w.S n) (w.S (n + 1)) := fun s hs => ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩
    have H0 : ∀ s, ∃ G', s ∈ Set.Ioo a b → HasDerivAt (heap w h p H C x y X ν) G' s ∧ ‖Regardless.off σ C H ν (w.pace s) (w.b₃ s) (-2 * w.q * w.b₃ s / s) (sea w h p C x s) (fades w h p C x n s) x y s‖ ≤ G' := fun s => by
      by_cases hs : s ∈ Set.Ioo a b
      · have k := hX s ((w.mono (Nat.zero_le n)).trans (ins s hs).1.le)
        obtain ⟨G', d, l⟩ := off_heap (ν := ν) st so hC q1 hσ on (ins s hs) k.1 k.2
        exact ⟨G', fun _ => ⟨d, l⟩⟩
      · exact ⟨0, fun h => absurd h hs⟩
    choose G' hG using H0
    refine slide hab (cf.mono sub) (cG.mono sub) (f' := fun s => exp (-(σ * I * ν * ((time w s : ℝ) : ℂ))) * Regardless.off σ C H ν (w.pace s) (w.b₃ s) (-2 * w.q * w.b₃ s / s) (sea w h p C x s) (fades w h p C x n s) x y s) (fun s hs => ?_) (fun s hs => (hG s hs).1) fun s hs => ?_
    · have s0 : 0 < s := Sky.late (ins s hs).1.le
      have dt := ((lift (time_moves (w := w) s0)).const_mul ((σ : ℂ) * I * ν)).neg.cexp
      refine (dt.mul (moves st so hC e σ σ2 on (ins s hs))).congr_deriv ?_
      simp only [Pi.neg_apply]; push_cast; ring
    · rw [norm_mul, unit, one_mul]; exact (hG s hs).2
  have far : ∀ s t, w.S 0 ≤ s → s ≤ t → ‖f t - f s‖ ≤ heap w h p H C x y X ν t - heap w h p H C x y X ν s := fun s t hs hst => by
    obtain ⟨N, hN⟩ := (all.eventually_ge_atTop t).exists
    refine link (S := fun n => w.S (n + o)) (fun n a b h1 h2 h3 => near (n + o) (Nat.le_add_left o n) a b h1 h2 ?_) N s t ?_ hst (hN.trans (w.mono (Nat.le_add_right N o)))
    · have : n + 1 + o = n + o + 1 := by ring
      simpa only [this] using h3
    · show w.S (0 + o) ≤ s
      rwa [Nat.zero_add, ho]
  have k0 := w.k0
  have q0 : 0 < w.q := by linarith
  have γ := Sky.γ0 (w := w)
  have top : ∀ s, w.S 0 ≤ s → heap w h p H C x y X ν s ≤ ‖C‖ * ((2 * w.q + 2 + |ν| / w.k) * (X ^ 2 * ((1 / (2 * w.q - w.r) + 1 / (2 * w.q + 2)) * ∑' j, drag w j))) := fun s hs => by
    obtain ⟨N, hN, oN⟩ := ((all.eventually_ge_atTop s).and (eventually_gt_atTop o)).exists
    obtain ⟨n, on, -, h'⟩ := later w.mono ho oN ⟨hs, hN⟩
    have s0 : 0 < s := Sky.late hs
    have b := (Sky.b_pos (w := w) s0).2.2
    have E0 := whole_nonneg st so s1 light on h'
    have R := ramp_le s1 h'
    have t0 : 0 ≤ tail w s := by
      have : 0 < 3 * w.q - 1 := by linarith
      have := Real.rpow_pos_of_pos s0 (-(3 * w.q - 1))
      unfold tail; positivity
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have u1 : 0 ≤ X ^ 2 * ((|ν| + ‖H‖) * w.b₃ s + (2 * |ν| * ‖H‖ + 3 / 2 * ν ^ 2) * tail w s) := by positivity
    have u2 : -(whole w h p H x y s) / (2 * w.q - w.r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) γ.le
    have u3 : 0 ≤ ‖H‖ / (2 * w.q - w.r) * w.b₃ s := by positivity
    have u4 : (1 / (2 * w.q - w.r) + 1 / (2 * w.q + 2)) * ramp w s ≤ (1 / (2 * w.q - w.r) + 1 / (2 * w.q + 2)) * ∑' j, drag w j := mul_le_mul_of_nonneg_left R (by positivity)
    have u5 := mul_le_mul_of_nonneg_left (by linarith : (1 / (2 * w.q - w.r) + 1 / (2 * w.q + 2)) * ramp w s - ‖H‖ / (2 * w.q - w.r) * w.b₃ s ≤ (1 / (2 * w.q - w.r) + 1 / (2 * w.q + 2)) * ∑' j, drag w j) (sq_nonneg X)
    have u6 := mul_le_mul_of_nonneg_left (add_le_add u2 u5) (by positivity : 0 ≤ 2 * w.q + 2 + |ν| / w.k)
    rw [zero_add] at u6
    linarith
  obtain ⟨L, hL, -⟩ := limit far top
  refine ⟨L, ?_⟩
  -- the corrections die out
  have b0 : Tendsto w.b₃ atTop (𝓝 0) := by
    have t : Tendsto (fun s : ℝ => 1 / w.k ^ 2 * s⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (1 / w.k ^ 2)
      rwa [mul_zero] at this
    refine squeeze_zero' ((eventually_gt_atTop 0).mono fun s hs => (Sky.b_pos hs).2.2) ((eventually_ge_atTop 1).mono fun s hs => ?_) t
    rw [Sky.b₃, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs (by linarith)) (by positivity)
  have small : Tendsto (fun s => exp (-(σ * I * ν * ((time w s : ℝ) : ℂ))) * (((ν * w.b₃ s / 2 : ℝ) : ℂ) * size C x s + σ * I * (((ν * w.b₃ s / 4 : ℝ) : ℂ) * both C x y s))) atTop (𝓝 0) := by
    have t : Tendsto (fun s => |ν| * w.b₃ s * (‖C‖ * X ^ 2)) atTop (𝓝 0) := by simpa using (b0.const_mul |ν|).mul_const (‖C‖ * X ^ 2)
    refine squeeze_zero_norm' ((eventually_ge_atTop (w.S 0)).mono fun s hs => ?_) t
    obtain ⟨hx, hy⟩ := hX s hs
    have b := (Sky.b_pos (w := w) (Sky.late hs)).2.2
    have X0 : 0 ≤ X := (norm_nonneg _).trans hx
    have pair : ∀ u v : F, ‖u‖ ≤ X → ‖v‖ ≤ X → ‖inner ℂ u (C v)‖ ≤ ‖C‖ * X ^ 2 := fun u v hu hv => by
      refine (norm_inner_le_norm _ _).trans ?_
      calc ‖u‖ * ‖C v‖ ≤ X * (‖C‖ * X) := mul_le_mul hu ((C.le_opNorm v).trans (by gcongr)) (norm_nonneg _) X0
        _ = _ := by ring
    have n1 : ‖size C x s‖ ≤ ‖C‖ * X ^ 2 := pair _ _ hx hx
    have n2 : ‖both C x y s‖ ≤ 2 * (‖C‖ * X ^ 2) := (norm_add_le _ _).trans (by linarith [pair _ _ hx hy, pair _ _ hy hx])
    have si : ‖(σ : ℂ) * I‖ = 1 := by rw [norm_mul, norm_I, norm_real, Real.norm_eq_abs, hσ, mul_one]
    rw [norm_mul, unit, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, si, one_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_mul, abs_of_nonneg b, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc |ν| * w.b₃ s / 2 * ‖size C x s‖ + |ν| * w.b₃ s / 4 * ‖both C x y s‖ ≤ |ν| * w.b₃ s / 2 * (‖C‖ * X ^ 2) + |ν| * w.b₃ s / 4 * (2 * (‖C‖ * X ^ 2)) := by gcongr
      _ = _ := by ring
  have fin := hL.sub small
  rw [sub_zero] at fin
  refine fin.congr fun s => ?_
  simp only [hf, Regardless.part]; ring

#print axioms calm
#print axioms whole_moves
#print axioms off_heap
#print axioms exactly
end Exactly
