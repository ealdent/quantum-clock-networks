import Exactly

/- The energy of the waves fades, compared with the energy of empty space, again and
   again to any small amount. So the growing part of the state itself carries matter that
   turns with the time. -/
namespace Dwindle
open Filter Topology Complex Quiet Crowd Entry Ahead Matter Toll Endless Sea Spent Regardless Exactly

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {w : Sky} {h p : ℕ → Module.End ℂ F} {H C : F →L[ℂ] F} {x y : ℝ → F} {o : ℕ}

/-- **The energy of all waves together fades.** Beyond every size there is a size at which it is as small
    as one likes, also when it is seen with a quantity of the matter. -/
theorem fade (st : ∀ N, Stage h p H N) (so : ∀ N, Solves w h p H o N x y fun _ => 0) (ho : w.S o = w.S 0) (hC : ∀ N, Of h p N C)
    (s1 : Summable w.first) (light : ∑' j, w.first j + w.b₃ (w.S 0) * ‖H‖ ≤ 1 / 2) (all : Tendsto w.S atTop atTop)
    {ε : ℝ} (ε0 : 0 < ε) (a : ℝ) : ∃ s, a ≤ s ∧ w.S 0 ≤ s ∧ ‖sea w h p C x s‖ ≤ ε := by
  by_contra no
  push_neg at no
  obtain ⟨X, hX⟩ := calm st so ho s1 light all
  have q0 := Sky.q0 (w := w)
  have r0 := w.r0
  have γ := Sky.γ0 (w := w)
  obtain ⟨m, hm, om⟩ := ((all.eventually_ge_atTop a).and (eventually_ge_atTop o)).exists
  set δ := ε / (‖C‖ + 1) with hδ
  have c1 : 0 < ‖C‖ + 1 := by positivity
  have δ0 : 0 < δ := by positivity
  set k := (2 * w.q - w.r) + (2 * w.q + 2) with hk
  let G : ℝ → ℝ := fun s => -(whole w h p H x y s) + (X ^ 2 * (k / (2 * w.q + 2)) * ramp w s - ‖H‖ * X ^ 2 * w.b₃ s) - (2 * w.q - w.r) * δ * Real.log s
  -- as long as the energy does not fade, the expansion keeps drawing on a finite stock
  have near : ∀ n, ∀ u v, w.S (n + m) ≤ u → u ≤ v → v ≤ w.S (n + 1 + m) → ‖(0 : ℝ) - 0‖ ≤ G v - G u := fun n u v hu huv hv => by
    rw [show n + 1 + m = n + m + 1 by ring] at hv
    have on : o ≤ n + m := om.trans (Nat.le_add_left m n)
    have sub : Set.Icc u v ⊆ Set.Icc (w.S (n + m)) (w.S (n + m + 1)) := Set.Icc_subset_Icc hu hv
    have pos : ∀ s ∈ Set.Icc (w.S (n + m)) (w.S (n + m + 1)), 0 < s := fun s hs => Sky.late hs.1
    have cG : ContinuousOn G (Set.Icc (w.S (n + m)) (w.S (n + m + 1))) := by
      have c2 : ContinuousOn (whole w h p H x y) (Set.Icc (w.S (n + m)) (w.S (n + m + 1))) := by
        have c1 := part_cont st so of_one 0 0 on
        have : whole w h p H x y = fun s => (Regardless.part 0 (ContinuousLinearMap.id ℂ F) H 0 w.b₃ (sea w h p (ContinuousLinearMap.id ℂ F) x) x y s).re := by
          funext t; simp [whole, Regardless.part]
        rw [this]; exact continuous_re.comp_continuousOn c1
      have c3 := ramp_cont (w := w) (n + m)
      have c4 : ContinuousOn w.b₃ (Set.Icc (w.S (n + m)) (w.S (n + m + 1))) := fun s hs => (b₃_moves (pos s hs)).continuousAt.continuousWithinAt
      have c5 : ContinuousOn Real.log (Set.Icc (w.S (n + m)) (w.S (n + m + 1))) := fun s hs => (Real.continuousAt_log (pos s hs).ne').continuousWithinAt
      exact (c2.neg.add ((continuousOn_const.mul c3).sub (continuousOn_const.mul c4))).sub (continuousOn_const.mul c5)
    refine slide (f := fun _ => (0 : ℝ)) (f' := fun _ => 0) (G' := fun s => -((fades w h p (ContinuousLinearMap.id ℂ F) x (n + m) s).re + -2 * w.q * w.b₃ s / s * (inner ℂ (x s) (H (x s))).re) +
        (X ^ 2 * (k / (2 * w.q + 2)) * ((2 * w.q + 2) / s * bars w (n + m) s) - ‖H‖ * X ^ 2 * (-2 * w.q * w.b₃ s / s)) - (2 * w.q - w.r) * δ * s⁻¹)
      huv continuousOn_const (cG.mono sub) (fun s _ => hasDerivAt_const s _) (fun s hs => ?_) fun s hs => ?_
    · have hs' : s ∈ Set.Ioo (w.S (n + m)) (w.S (n + m + 1)) := ⟨hu.trans_lt hs.1, hs.2.trans_le hv⟩
      have s0 : 0 < s := Sky.late hs'.1.le
      exact ((whole_moves st so on hs').neg.add (((ramp_moves hs').const_mul _).sub ((b₃_moves s0).const_mul _))).sub ((Real.hasDerivAt_log s0.ne').const_mul _)
    · have hs' : s ∈ Set.Icc (w.S (n + m)) (w.S (n + m + 1)) := sub ⟨hs.1.le, hs.2.le⟩
      have s0 : 0 < s := Sky.late hs'.1
      have S0 : w.S 0 ≤ s := (w.mono (Nat.zero_le _)).trans hs'.1
      have b := (Sky.b_pos (w := w) s0).2.2
      have x2 : ‖x s‖ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hX s S0).1 2
      set W := lively w h p x (n + m) s with hW
      set B := bars w (n + m) s with hB
      have B0 : 0 ≤ B := Finset.sum_nonneg fun j _ => bar_nonneg s0
      have W0 : 0 ≤ W := Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg (Sky.b_pos s0).1 (sq_nonneg _)) (mul_nonneg (Sky.β_pos s0 j) (sq_nonneg _))
      have big : δ ≤ W + B * X ^ 2 := by
        have l := (no s (hm.trans ((w.mono (Nat.le_add_left m n)).trans hs'.1)) S0).le.trans (sea_le st so hC on hs')
        have l2 : W + B * ‖x s‖ ^ 2 ≤ W + B * X ^ 2 := add_le_add le_rfl (mul_le_mul_of_nonneg_left x2 B0)
        rw [hδ, div_le_iff₀ c1]
        calc ε ≤ ‖C‖ * (W + B * ‖x s‖ ^ 2) := l
          _ ≤ ‖C‖ * (W + B * X ^ 2) := mul_le_mul_of_nonneg_left l2 (norm_nonneg _)
          _ ≤ (W + B * X ^ 2) * (‖C‖ + 1) := by nlinarith [mul_nonneg B0 (sq_nonneg X)]
      have d1 := fades_down (x := x) st hs'.1
      set b' := 2 * w.q * w.b₃ s / s with hb'
      have b0' : 0 ≤ b' := by positivity
      have hb'' : -2 * w.q * w.b₃ s / s = -b' := by rw [hb']; ring
      have d2 := mul_le_mul_of_nonneg_left (abs_le.mp (matter_abs (H := H) (x s))).1 b0'
      have d4 := mul_le_mul_of_nonneg_left x2 (by positivity : 0 ≤ (2 * w.q + 2) / s * B)
      have d5 := mul_le_mul_of_nonneg_left x2 (by positivity : 0 ≤ b' * ‖H‖)
      have d6 := mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ (2 * w.q - w.r) / s)
      have e1 : X ^ 2 * (k / (2 * w.q + 2)) * ((2 * w.q + 2) / s * B) = (2 * w.q - w.r) / s * (B * X ^ 2) + (2 * w.q + 2) / s * B * X ^ 2 := by
        have : 2 * w.q + 2 ≠ 0 := by positivity
        rw [hk]; field_simp
      have e2 : (2 * w.q - w.r) * δ * s⁻¹ = (2 * w.q - w.r) / s * δ := by ring
      rw [norm_zero]
      beta_reduce
      rw [hb'', ← hB, e1, e2]
      rw [mul_add] at d6
      nlinarith
  have up : ∀ t, w.S m ≤ t → G (w.S m) ≤ G t := fun t ht => by
    obtain ⟨N, hN⟩ := (all.eventually_ge_atTop t).exists
    have := link (f := fun _ => (0 : ℝ)) (G := G) (S := fun n => w.S (n + m)) near N (w.S m) t (by simp) ht (hN.trans (w.mono (Nat.le_add_right N m)))
    simp only [sub_zero, norm_zero] at this
    linarith
  -- the stock is finite
  have dn : ∀ t, w.S 0 ≤ t → G t ≤ X ^ 2 * (k / (2 * w.q + 2)) * (∑' j, drag w j) - (2 * w.q - w.r) * δ * Real.log t := fun t ht => by
    obtain ⟨N, hN, oN⟩ := ((all.eventually_ge_atTop t).and (eventually_gt_atTop o)).exists
    obtain ⟨n, on, -, h'⟩ := later w.mono ho oN ⟨ht, hN⟩
    have E0 := whole_nonneg st so s1 light on h'
    have t0 : 0 < t := Sky.late ht
    have b := (Sky.b_pos (w := w) t0).2.2
    have R := mul_le_mul_of_nonneg_left (ramp_le s1 h') (by rw [hk]; positivity : 0 ≤ X ^ 2 * (k / (2 * w.q + 2)))
    have : 0 ≤ ‖H‖ * X ^ 2 * w.b₃ t := by positivity
    simp only [G]
    linarith
  have ev := (Real.tendsto_log_atTop.eventually_gt_atTop ((X ^ 2 * (k / (2 * w.q + 2)) * (∑' j, drag w j) - G (w.S m)) / ((2 * w.q - w.r) * δ))).and (eventually_ge_atTop (w.S m))
  obtain ⟨t, h1, h2⟩ := ev.exists
  rw [div_lt_iff₀ (mul_pos γ δ0)] at h1
  have := (up t h2).trans (dn t ((w.mono (Nat.zero_le m)).trans h2))
  linarith

/-- **The matter in the growing part of the state turns with the time.** Here the growing part is
    (x + i y)/2, and (x - i y)/2 is the shrinking one. Beyond every size there are sizes at which the mean of C in it, turned back by
    the time, is as close as one likes to one and the same number L. -/
theorem state (st : ∀ N, Stage h p H N) (so : ∀ N, Solves w h p H o N x y fun _ => 0) (ho : w.S o = w.S 0) (hC : ∀ N, Of h p N C) (q1 : 1 ≤ w.q)
    (s1 : Summable w.first) (light : ∑' j, w.first j + w.b₃ (w.S 0) * ‖H‖ ≤ 1 / 2) (all : Tendsto w.S atTop atTop)
    {ν : ℝ} (e : ∀ x, H (C x) - C (H x) = (ν : ℂ) • C x) {σ : ℝ} (hσ : |σ| = 1) :
    ∃ L : ℂ, ∀ ε, 0 < ε → ∀ a, ∃ s, a ≤ s ∧
      ‖exp (-(σ * I * ν * ((time w s : ℝ) : ℂ))) * inner ℂ ((1 / 2 : ℂ) • (x s + (σ * I) • y s)) (C ((1 / 2 : ℂ) • (x s + (σ * I) • y s))) - L‖ ≤ ε := by
  obtain ⟨X, hX⟩ := calm st so ho s1 light all
  obtain ⟨L, hL⟩ := exactly st so ho hC q1 s1 light all e hσ
  have σ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  refine ⟨L / 4, fun ε ε0 a => ?_⟩
  have b0 : Tendsto (fun s => w.b₃ s * (‖C‖ * ‖H‖ * X ^ 2)) atTop (𝓝 0) := by
    have k0 := w.k0
    have t : Tendsto (fun s : ℝ => 1 / w.k ^ 2 * s⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (1 / w.k ^ 2)
      rwa [mul_zero] at this
    have : Tendsto w.b₃ atTop (𝓝 0) := by
      refine squeeze_zero' ((eventually_gt_atTop 0).mono fun s hs => (Sky.b_pos hs).2.2) ((eventually_ge_atTop 1).mono fun s hs => ?_) t
      rw [Sky.b₃, ← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs (by linarith)) (by positivity)
    simpa using this.mul_const (‖C‖ * ‖H‖ * X ^ 2)
  obtain ⟨a₁, h₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hL ε ε0).and (b0.eventually (gt_mem_nhds ε0)))
  obtain ⟨s, hs, S0, small⟩ := fade st so ho hC s1 light all ε0 (max a a₁)
  refine ⟨s, (le_max_left _ _).trans hs, ?_⟩
  obtain ⟨n1, n2⟩ := h₁ s ((le_max_right _ _).trans hs)
  rw [split s σ2, dist_eq_norm] at n1
  have u : ‖exp (-(σ * I * ν * ((time w s : ℝ) : ℂ)))‖ = 1 := by
    rw [show -((σ : ℂ) * I * ν * ((time w s : ℝ) : ℂ)) = ((-(σ * ν * time w s) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have b := (Sky.b_pos (w := w) (Sky.late S0)).2.2
  have n3 : ‖((w.b₃ s : ℝ) : ℂ) * inner ℂ (x s) (C (H (x s)))‖ ≤ ε := by
    refine le_trans ?_ n2.le
    have hx := (hX s S0).1
    have X0 : 0 ≤ X := (norm_nonneg _).trans hx
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg b]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) b
    calc ‖x s‖ * ‖C (H (x s))‖ ≤ X * (‖C‖ * (‖H‖ * X)) := mul_le_mul hx ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((H.le_opNorm _).trans (by gcongr)) (norm_nonneg _))) (norm_nonneg _) X0
      _ = _ := by ring
  set E := exp (-(σ * I * ν * ((time w s : ℝ) : ℂ))) with hE
  set P := inner ℂ ((1 / 2 : ℂ) • (x s + (σ * I) • y s)) (C ((1 / 2 : ℂ) • (x s + (σ * I) • y s))) with hP
  have eq : E * P - L / 4 = (1 / 4 : ℂ) * ((E * (4 * P + sea w h p C x s + ((w.b₃ s : ℝ) : ℂ) * inner ℂ (x s) (C (H (x s)))) - L) - E * sea w h p C x s - E * (((w.b₃ s : ℝ) : ℂ) * inner ℂ (x s) (C (H (x s))))) := by ring
  rw [eq, norm_mul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
  have t := (norm_sub_le ((E * (4 * P + sea w h p C x s + ((w.b₃ s : ℝ) : ℂ) * inner ℂ (x s) (C (H (x s)))) - L) - E * sea w h p C x s) (E * (((w.b₃ s : ℝ) : ℂ) * inner ℂ (x s) (C (H (x s)))))).trans (add_le_add (norm_sub_le _ _) le_rfl)
  rw [norm_mul E, norm_mul E, u, one_mul, one_mul] at t
  linarith

#print axioms fade
#print axioms state
end Dwindle
