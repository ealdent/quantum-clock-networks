import Unlimited

/- **The main theorem.** Every solution of the constraint ends with Schrödinger's equation and one time, for ever, although waves keep coming in and no energy has an upper limit. -/
namespace Limitless
open Complex Set Filter Topology Fields Budget Hush Realm Follow Driven Single Heavier Circle Bounded Unlimited

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {U : World E} {o : ℕ} {x y : ℝ → E}

/-- The universe grows without end. -/
theorem out (h : U.Holds) : Tendsto U.S atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  have ν0 := h.ν0
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (U.ν * b ^ 2)] with n hn
  by_contra c
  push_neg at c
  have := h.room n
  have := pow_lt_pow_left₀ c (h.Sp n).le two_ne_zero
  nlinarith

/-- What changes at most at the rate ρ between arrivals, and not at all at an arrival, has a limit, if the sum G of ρ over all later sizes goes to zero. -/
theorem settles (h : U.Holds) {n₀ : ℕ} {w : ℕ → ℝ → ℂ} {ρ G : ℝ → ℝ} (step : ∀ n, n₀ ≤ n → w (n + 1) (U.S (n + 1)) = w n (U.S (n + 1)))
    (d : ∀ n, n₀ ≤ n → ∀ s ∈ U.D n, ∃ d, HasDerivWithinAt (w n) d (U.D n) s ∧ ‖d‖ ≤ ρ s) (dG : ∀ s, U.S n₀ ≤ s → HasDerivAt G (-ρ s) s) (G0 : ∀ s, U.S n₀ ≤ s → 0 ≤ G s) (lim : Tendsto G atTop (𝓝 0)) :
    ∃ L : ℂ, ∀ n, n₀ ≤ n → ∀ s ∈ U.D n, ‖w n s - L‖ ≤ G s := by
  have one : ∀ n, n₀ ≤ n → ∀ s ∈ U.D n, ∀ t ∈ U.D n, s ≤ t → ‖w n t - w n s‖ ≤ G s - G t := fun n l s hs t ht st => by
    have sub : Icc s t ⊆ U.D n := Icc_subset_Icc hs.1 ht.2
    have big : ∀ u ∈ Icc s t, U.S n₀ ≤ u := fun u hu => (h.mono l).trans (sub hu).1
    choose! w' hw' using d n l
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun u => w n u - w n s) (f' := w') (B := fun u => G s - G u) (B' := ρ) (a := s) (b := t)
      (fun u hu => (((hw' u (sub hu)).1.continuousWithinAt).mono sub).sub continuousWithinAt_const)
      (fun u hu => (((hw' u (sub ⟨hu.1, hu.2.le⟩)).1.mono sub).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)).sub_const (w n s)) (by simp)
      (fun u hu => continuousWithinAt_const.sub (dG u (big u hu)).continuousAt.continuousWithinAt)
      (fun u hu => ((dG u (big u ⟨hu.1, hu.2.le⟩)).hasDerivWithinAt.const_sub (G s)).congr_deriv (neg_neg _))
      (fun u hu => (hw' u (sub ⟨hu.1, hu.2.le⟩)).2) (right_mem_Icc.mpr st)
    exact this
  have aD : ∀ n, U.S n ∈ U.D n := fun n => ⟨le_rfl, h.mono (Nat.le_succ n)⟩
  have far : ∀ n, n₀ ≤ n → ∀ s ∈ U.D n, ∀ m, n + 1 ≤ m → ‖w m (U.S m) - w n s‖ ≤ G s - G (U.S m) := fun n l s hs m nm => by
    induction m, nm using Nat.le_induction with
    | base =>
      rw [step n l]; exact one n l s hs _ (at_door h n).1 hs.2
    | succ m nm ih =>
      rw [step m (by omega)]
      have k := one m (by omega) _ (aD m) _ (at_door h m).1 (h.mono (Nat.le_succ m))
      calc _ = ‖(w m (U.S (m + 1)) - w m (U.S m)) + (w m (U.S m) - w n s)‖ := by congr 1; ring
        _ ≤ (G (U.S m) - G (U.S (m + 1))) + (G s - G (U.S m)) := (norm_add_le _ _).trans (add_le_add k ih)
        _ = _ := by ring
  have near : ∀ n, n₀ ≤ n → ∀ s ∈ U.D n, ∀ m, n + 1 ≤ m → ‖w m (U.S m) - w n s‖ ≤ G s := fun n l s hs m nm => (far n l s hs m nm).trans (sub_le_self _ (G0 _ (h.mono (by omega))))
  have cau : CauchySeq fun m : ℕ => w m (U.S m) := by
    rw [← cauchySeq_shift n₀]
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 2 * G (U.S (N + n₀))) (fun n m N hn hm => ?_) ?_
    · have g : ∀ n, N ≤ n → ‖w (n + n₀) (U.S (n + n₀)) - w (N + n₀) (U.S (N + n₀))‖ ≤ G (U.S (N + n₀)) := fun n hn => by
        rcases hn.eq_or_lt with e | l
        · rw [e, sub_self, norm_zero]; exact G0 _ (h.mono (by omega))
        · exact near (N + n₀) (by omega) _ (aD _) (n + n₀) (by omega)
      rw [dist_eq_norm, show w (n + n₀) (U.S (n + n₀)) - w (m + n₀) (U.S (m + n₀)) = (w (n + n₀) (U.S (n + n₀)) - w (N + n₀) (U.S (N + n₀))) - (w (m + n₀) (U.S (m + n₀)) - w (N + n₀) (U.S (N + n₀))) by ring]
      exact (norm_sub_le _ _).trans (by linarith [g n hn, g m hm])
    · simpa using ((lim.comp (out h)).comp (tendsto_add_atTop_nat n₀)).const_mul 2
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete cau
  refine ⟨L, fun n l s hs => ?_⟩
  refine le_of_tendsto ((tendsto_const_nhds.sub hL).norm : Tendsto (fun m : ℕ => ‖w n s - w m (U.S m)‖) atTop (𝓝 ‖w n s - L‖)) ?_
  filter_upwards [eventually_ge_atTop (n + 1)] with m hm
  rw [norm_sub_rev]; exact near n l s hs m hm

/-- What dies out. -/
noncomputable def err (γ s : ℝ) : ℝ := γ * s ^ (-(1 / 4) : ℝ) + s ^ (-(11 / 12) : ℝ)

/-- **The mean of every quantity goes to a limit.** The number Λ is the same for all quantities. -/
theorem means (h : U.Holds) (R : U.Run o x y) {N D B : ℝ} (u : ∀ M, Under U o M x y N D) (B0 : 0 ≤ B) (b : ∀ n, o ≤ n → ∀ s ∈ U.D n, ‖x s‖ + ‖y s‖ ≤ B) :
    ∃ Λ, 0 ≤ Λ ∧ ∀ σ A a γ m, Notices U σ A a γ m → ∃ L : ℂ, ∀ n, o ≤ n → m ≤ n → ∀ s ∈ U.D n, ‖inner ℂ (side x y σ s) (A s (side x y σ s)) - L‖ ≤ Λ * a * err γ s := by
  have S0 := h.S0; have k0 := h.k0; have r0 := h.r0; have D0 := (u 0).D0
  set c₁ := U.k * D / 2 + (U.k * U.S 0 ^ (-(1 / 12) : ℝ) / 8 + U.S 0 ^ (-(13 / 12) : ℝ) / 4) * B with hc₁
  have z1 := Real.rpow_nonneg S0.le (-(1 / 12) : ℝ)
  have z2 := Real.rpow_nonneg S0.le (-(13 / 12) : ℝ)
  have c10 : 0 ≤ c₁ := by positivity
  refine ⟨4 * B * c₁ + 12 / 11 * ((U.r + 2) * D * B) + D * B + U.S 0 ^ (-(13 / 12) : ℝ) * B ^ 2 / 4, by positivity, fun σ A a γ m f => ?_⟩
  have a0 := f.a0; have γ0 := f.γ0
  -- powers
  have pw : ∀ s, U.S 0 ≤ s → s * s ^ (-(4 / 3) : ℝ) * (s ^ (1 / 12 : ℝ) / s) = s ^ (-(5 / 4) : ℝ) ∧ s * (s ^ (-(4 / 3) : ℝ) / s) ≤ U.S 0 ^ (-(1 / 12) : ℝ) * s ^ (-(5 / 4) : ℝ) ∧ s ^ (-(4 / 3) : ℝ) / s ≤ U.S 0 ^ (-(13 / 12) : ℝ) * s ^ (-(5 / 4) : ℝ) ∧
      s ^ (1 / 12 : ℝ) / s ^ 2 = s ^ (-(23 / 12) : ℝ) ∧ s ^ (1 / 12 : ℝ) / s = s ^ (-(11 / 12) : ℝ) ∧ s ^ (-(4 / 3) : ℝ) ≤ U.S 0 ^ (-(13 / 12) : ℝ) * s ^ (-(1 / 4) : ℝ) := fun s hs => by
    have p := S0.trans_le hs
    have e1 : s ^ (1 / 12 : ℝ) / s = s ^ (-(11 / 12) : ℝ) := by nth_rw 2 [← Real.rpow_one s]; rw [← Real.rpow_sub p]; norm_num
    have e2 : s ^ (1 / 12 : ℝ) / s ^ 2 = s ^ (-(23 / 12) : ℝ) := by rw [← Real.rpow_natCast s 2, ← Real.rpow_sub p]; norm_num
    have g1 : s ^ (-(1 / 12) : ℝ) ≤ U.S 0 ^ (-(1 / 12) : ℝ) := Real.rpow_le_rpow_of_nonpos S0 hs (by norm_num)
    have g2 : s ^ (-(13 / 12) : ℝ) ≤ U.S 0 ^ (-(13 / 12) : ℝ) := Real.rpow_le_rpow_of_nonpos S0 hs (by norm_num)
    have q1 := Real.rpow_nonneg p.le (-(5 / 4) : ℝ)
    have q2 := Real.rpow_nonneg p.le (-(1 / 4) : ℝ)
    refine ⟨?_, ?_, ?_, e2, e1, ?_⟩
    · rw [e1]; nth_rw 1 [← Real.rpow_one s]; rw [rj p rfl, rj p rfl]; norm_num
    · have : s * (s ^ (-(4 / 3) : ℝ) / s) = s ^ (-(1 / 12) : ℝ) * s ^ (-(5 / 4) : ℝ) := by rw [mul_div_cancel₀ _ p.ne', rj p rfl]; norm_num
      rw [this]; gcongr
    · have : s ^ (-(4 / 3) : ℝ) / s = s ^ (-(13 / 12) : ℝ) * s ^ (-(5 / 4) : ℝ) := by nth_rw 2 [← Real.rpow_one s]; rw [← Real.rpow_sub p, rj p rfl]; norm_num
      rw [this]; gcongr
    · have : s ^ (-(4 / 3) : ℝ) = s ^ (-(13 / 12) : ℝ) * s ^ (-(1 / 4) : ℝ) := by rw [rj p rfl]; norm_num
      rw [this]; gcongr
  -- the rate of change of the meter
  have rate : ∀ n, max o m ≤ n → ∀ s ∈ U.D n, ∃ d, HasDerivWithinAt (meter U σ A x y n) d (U.D n) s ∧ ‖d‖ ≤ B * c₁ * a * γ * s ^ (-(5 / 4) : ℝ) + (U.r + 2) * D * B * a * s ^ (-(23 / 12) : ℝ) := fun n l s hs => by
    have l1 := (le_max_left o m).trans l
    have l2 := (le_max_right o m).trans l
    have p := h.pos hs.1
    have s0 : U.S 0 ≤ s := (h.S_ge n).trans hs.1
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := pw s s0
    obtain ⟨d, hd, nd⟩ := meter_rate h R f l1 l2 hs
    have g := gapA (x := x) (y := y) h f l2 hs
    have b1 := b n l1 s hs
    have t1 := (u (n + 1)).one n l1 (Nat.lt_succ_self n) s hs
    have t2 := (u (n + 1)).two n l1 (Nat.lt_succ_self n) s hs
    have w := Real.rpow_nonneg p.le (-(4 / 3) : ℝ)
    have w5 := Real.rpow_nonneg p.le (-(5 / 4) : ℝ)
    have t2' : ‖U.T' n s (x s)‖ ≤ (U.r + 2) * D * s ^ (-(23 / 12) : ℝ) := t2.trans (le_of_eq (by rw [← p4]; ring))
    have w6 := Real.rpow_nonneg p.le (-(23 / 12) : ℝ)
    have g2 : ‖gap U.κ (U.T n) (U.T' n) (lA A) (mA σ A) x y s‖ ≤ c₁ * a * γ * s ^ (-(5 / 4) : ℝ) + 1 / 2 * a * ((U.r + 2) * D * s ^ (-(23 / 12) : ℝ)) := by
      refine g.trans ?_
      unfold World.κ
      calc _ ≤ U.k * s * (1 / 2 * (a * (γ * s ^ (-(4 / 3) : ℝ))) * (D * s ^ (1 / 12 : ℝ) / s) + 1 / 8 * (a * (γ * s ^ (-(4 / 3) : ℝ)) / s) * B) + 1 / 4 * (a * (γ * s ^ (-(4 / 3) : ℝ)) / s) * B + 1 / 2 * a * ((U.r + 2) * D * s ^ (-(23 / 12) : ℝ)) := by gcongr
        _ = a * γ * (U.k * D / 2 * (s * s ^ (-(4 / 3) : ℝ) * (s ^ (1 / 12 : ℝ) / s)) + U.k / 8 * B * (s * (s ^ (-(4 / 3) : ℝ) / s)) + 1 / 4 * B * (s ^ (-(4 / 3) : ℝ) / s)) + 1 / 2 * a * ((U.r + 2) * D * s ^ (-(23 / 12) : ℝ)) := by ring
        _ ≤ a * γ * (U.k * D / 2 * s ^ (-(5 / 4) : ℝ) + U.k / 8 * B * (U.S 0 ^ (-(1 / 12) : ℝ) * s ^ (-(5 / 4) : ℝ)) + 1 / 4 * B * (U.S 0 ^ (-(13 / 12) : ℝ) * s ^ (-(5 / 4) : ℝ))) + 1 / 2 * a * ((U.r + 2) * D * s ^ (-(23 / 12) : ℝ)) := by rw [p1]; gcongr
        _ = _ := by rw [hc₁]; ring
    refine ⟨d, hd, nd.trans ?_⟩
    calc _ ≤ (U.r + 2) * D * s ^ (-(23 / 12) : ℝ) * (1 / 2 * a * B) + B * (c₁ * a * γ * s ^ (-(5 / 4) : ℝ) + 1 / 2 * a * ((U.r + 2) * D * s ^ (-(23 / 12) : ℝ))) := by gcongr
      _ = _ := by ring
  have pos : ∀ s, U.S (max o m) ≤ s → 0 < s := fun s hs => h.pos hs
  obtain ⟨L, hL⟩ := settles h (n₀ := max o m) (w := meter U σ A x y) (G := fun s => 4 * (B * c₁ * a * γ) * s ^ (-(1 / 4) : ℝ) + 12 / 11 * ((U.r + 2) * D * B * a) * s ^ (-(11 / 12) : ℝ))
    (fun n l => meter_step h R f ((le_max_left o m).trans l) ((le_max_right o m).trans l)) rate
    (fun s hs => by
      have d1 := (Wavelength.power_rate (-(1 / 4)) (pos s hs)).const_mul (4 * (B * c₁ * a * γ))
      have d2 := (Wavelength.power_rate (-(11 / 12)) (pos s hs)).const_mul (12 / 11 * ((U.r + 2) * D * B * a))
      refine (d1.add d2).congr_deriv ?_
      rw [show (-(1 / 4) - 1 : ℝ) = -(5 / 4) by norm_num, show (-(11 / 12) - 1 : ℝ) = -(23 / 12) by norm_num]; ring)
    (fun s hs => by have := pos s hs; positivity)
    (by
      have d1 := (Wavelength.power_dies (show (-(1 / 4) : ℝ) < 0 by norm_num)).const_mul (4 * (B * c₁ * a * γ))
      have d2 := (Wavelength.power_dies (show (-(11 / 12) : ℝ) < 0 by norm_num)).const_mul (12 / 11 * ((U.r + 2) * D * B * a))
      simpa using d1.add d2)
  refine ⟨L, fun n l1 l2 s hs => ?_⟩
  have p := h.pos hs.1
  have s0 : U.S 0 ≤ s := (h.S_ge n).trans hs.1
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := pw s s0
  have b1 := b n l1 s hs
  have t1 := (u (n + 1)).one n l1 (Nat.lt_succ_self n) s hs
  have t1' : ‖U.T n s (x s)‖ ≤ D * s ^ (-(11 / 12) : ℝ) := t1.trans (le_of_eq (by rw [← p5]; ring))
  have k1 := meter_shows (x := x) (y := y) h f l2 hs
  have k2 := hL n (max_le l1 l2) s hs
  have w1 := Real.rpow_nonneg p.le (-(1 / 4) : ℝ)
  have w2 := Real.rpow_nonneg p.le (-(11 / 12) : ℝ)
  have w4 := Real.rpow_nonneg p.le (-(4 / 3) : ℝ)
  have k3 : ‖inner ℂ (side x y σ s) (A s (side x y σ s)) - meter U σ A x y n s‖ ≤ D * s ^ (-(11 / 12) : ℝ) * (a * B) + 1 / 4 * (a * (γ * (U.S 0 ^ (-(13 / 12) : ℝ) * s ^ (-(1 / 4) : ℝ)))) * B ^ 2 := k1.trans (by gcongr)
  calc _ = ‖(inner ℂ (side x y σ s) (A s (side x y σ s)) - meter U σ A x y n s) + (meter U σ A x y n s - L)‖ := by congr 1; ring
    _ ≤ (D * s ^ (-(11 / 12) : ℝ) * (a * B) + 1 / 4 * (a * (γ * (U.S 0 ^ (-(13 / 12) : ℝ) * s ^ (-(1 / 4) : ℝ)))) * B ^ 2) + (4 * (B * c₁ * a * γ) * s ^ (-(1 / 4) : ℝ) + 12 / 11 * ((U.r + 2) * D * B * a) * s ^ (-(11 / 12) : ℝ)) := (norm_add_le _ _).trans (add_le_add k3 k2)
    _ = (4 * B * c₁ + U.S 0 ^ (-(13 / 12) : ℝ) * B ^ 2 / 4) * a * (γ * s ^ (-(1 / 4) : ℝ)) + (12 / 11 * ((U.r + 2) * D * B) + D * B) * a * s ^ (-(11 / 12) : ℝ) := by ring
    _ ≤ (4 * B * c₁ + 12 / 11 * ((U.r + 2) * D * B) + D * B + U.S 0 ^ (-(13 / 12) : ℝ) * B ^ 2 / 4) * a * (γ * s ^ (-(1 / 4) : ℝ)) + (4 * B * c₁ + 12 / 11 * ((U.r + 2) * D * B) + D * B + U.S 0 ^ (-(13 / 12) : ℝ) * B ^ 2 / 4) * a * s ^ (-(11 / 12) : ℝ) := by
        have h1 : 0 ≤ 12 / 11 * ((U.r + 2) * D * B) := by positivity
        have h2 : 0 ≤ 4 * B * c₁ := by positivity
        have h3 : 0 ≤ U.S 0 ^ (-(13 / 12) : ℝ) * B ^ 2 / 4 := by positivity
        have h4 : 0 ≤ D * B := by positivity
        have g1 : 0 ≤ a * (γ * s ^ (-(1 / 4) : ℝ)) := by positivity
        have g2 : 0 ≤ a * s ^ (-(11 / 12) : ℝ) := by positivity
        simp only [mul_assoc _ a _]
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) g1) (mul_le_mul_of_nonneg_right (by linarith) g2)
    _ = _ := by unfold err; ring

/-- The question whether wave i has left its quiet state is such a quantity. -/
theorem asks_wave (h : U.Holds) (σ : Bool) (i : ℕ) : Notices U σ (fun s => 1 - U.p σ i s) 1 (U.e * U.S i ^ (-(2 / 3) : ℝ) * (2 + 4 * (U.e / U.S 0) + 2 * U.r)) i := by
  have e0 := h.e0; have S0 := h.S0; have r0 := h.r0; have Si := h.Sp i
  have q : ∀ n, i ≤ n → ∀ s ∈ U.D n, U.T n s * (1 - U.p σ i s) - (1 - U.p σ i s) * U.T n s = -(U.K i s * U.p σ i s - U.p σ i s * U.K i s) ∧ U.T' n s * (1 - U.p σ i s) - (1 - U.p σ i s) * U.T' n s = -(U.K' i s * U.p σ i s - U.p σ i s * U.K' i s) ∧
      Commute (U.T n s - U.K i s) (-(U.K i s * U.p σ i s - U.p σ i s * U.K i s)) := fun n l s hs => by
    obtain ⟨c1, -, c2, c3⟩ := h.others l hs
    have k2 := (c2 σ).eq
    have k3 := (c3 σ).eq
    refine ⟨?_, ?_, ((c1.mul_right (c2 σ)).sub_right ((c2 σ).mul_right c1)).neg_right⟩
    · calc _ = -(U.K i s * U.p σ i s - U.p σ i s * U.K i s) - ((U.T n s - U.K i s) * U.p σ i s - U.p σ i s * (U.T n s - U.K i s)) := by noncomm_ring
        _ = _ := by rw [k2, sub_self, sub_zero]
    · calc _ = -(U.K' i s * U.p σ i s - U.p σ i s * U.K' i s) - ((U.T' n s - U.K' i s) * U.p σ i s - U.p σ i s * (U.T' n s - U.K' i s)) := by noncomm_ring
        _ = _ := by rw [k3, sub_self, sub_zero]
  have bounds : ∀ n, i ≤ n → ∀ s ∈ U.D n, Bd (U.K i s * U.p σ i s - U.p σ i s * U.K i s) (2 * U.ε i s) ∧ Bd (U.K i s * (U.K i s * U.p σ i s - U.p σ i s * U.K i s) - (U.K i s * U.p σ i s - U.p σ i s * U.K i s) * U.K i s) (4 * U.ε i s ^ 2) ∧
      Bd (U.K' i s * U.p σ i s - U.p σ i s * U.K' i s) (2 * (U.r / s * U.ε i s)) := fun n l s hs => by
    have li := h.into l hs
    have a := h.quiet σ i s li
    have := a.plain.comm a.plain a.asks (h.symK i s li) (h.symK' i s li) zero_le_one (h.ε0 (h.pos hs.1))
    simpa only [one_mul] using this
  have neg : ∀ {A : Op E} {c : ℝ}, Bd A c → Bd (-A) c := fun hA u => by rw [LinearMap.neg_apply, norm_neg]; exact hA u
  have eε : ∀ s, U.ε i s = U.e * U.S i ^ (-(2 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ) := fun s => rfl
  have z := Real.rpow_nonneg Si.le (-(2 / 3) : ℝ)
  have f1 : 0 ≤ U.e / U.S 0 := by positivity
  refine ⟨zero_le_one, by positivity, fun n l => ?_, fun n l s hs => ?_, fun n l s hs => ?_, fun n l s hs => ?_, fun n l s hs => ?_, fun n l => ?_⟩
  · refine ((Moves.one).sub (h.mp σ n i l)).congr fun s hs => ?_
    rw [(q n l s hs).1, zero_sub, smul_neg]
  · have a := (h.quiet σ i s (h.into l hs)).asks
    have : Asks (1 - U.p σ i s) := ⟨fun u v => by simp only [LinearMap.sub_apply, Module.End.one_apply, inner_sub_left, inner_sub_right, a.sym u v], by
      have := a.idem
      calc _ = 1 - U.p σ i s - U.p σ i s + U.p σ i s * U.p σ i s := by noncomm_ring
        _ = _ := by rw [this]; abel⟩
    exact this.le
  · have w := h.ε0 (i := i) (h.pos hs.1)
    rw [(q n l s hs).1]
    refine (neg (bounds n l s hs).1).mono ?_
    calc _ ≤ 2 * U.ε i s + (4 * (U.e / U.S 0) + 2 * U.r) * U.ε i s := le_add_of_nonneg_right (by positivity)
      _ = _ := by rw [eε]; ring
  · have p := h.pos hs.1
    have w := h.ε0 (i := i) p
    have w1 := (ε_le h (h.into l hs)).1
    obtain ⟨q1, -, q3⟩ := q n l s hs
    rw [q1]
    have k := q3.eq
    have e : U.T n s * -(U.K i s * U.p σ i s - U.p σ i s * U.K i s) - -(U.K i s * U.p σ i s - U.p σ i s * U.K i s) * U.T n s = -(U.K i s * (U.K i s * U.p σ i s - U.p σ i s * U.K i s) - (U.K i s * U.p σ i s - U.p σ i s * U.K i s) * U.K i s) := by
      calc _ = -(U.K i s * (U.K i s * U.p σ i s - U.p σ i s * U.K i s) - (U.K i s * U.p σ i s - U.p σ i s * U.K i s) * U.K i s) +
            ((U.T n s - U.K i s) * -(U.K i s * U.p σ i s - U.p σ i s * U.K i s) - -(U.K i s * U.p σ i s - U.p σ i s * U.K i s) * (U.T n s - U.K i s)) := by noncomm_ring
        _ = _ := by rw [k, sub_self, add_zero]
    rw [e]
    refine (neg (bounds n l s hs).2.1).mono ?_
    rw [le_div_iff₀ p]
    calc _ = 4 * (s * U.ε i s) * U.ε i s := by ring
      _ ≤ 4 * (U.e / U.S 0) * U.ε i s := by gcongr
      _ ≤ 4 * (U.e / U.S 0) * U.ε i s + (2 + 2 * U.r) * U.ε i s := le_add_of_nonneg_right (by positivity)
      _ = _ := by rw [eε]; ring
  · have p := h.pos hs.1
    have w := h.ε0 (i := i) p
    rw [(q n l s hs).2.1]
    refine (neg (bounds n l s hs).2.2).mono ?_
    rw [le_div_iff₀ p]
    calc _ = 2 * U.r * U.ε i s := by field_simp
      _ ≤ 2 * U.r * U.ε i s + (2 + 4 * (U.e / U.S 0)) * U.ε i s := le_add_of_nonneg_right (by positivity)
      _ = _ := by rw [eε]; ring
  · have ne : n + 1 ≠ i := by omega
    have li : U.S i ≤ U.S (n + 1) := h.mono (by omega)
    exact ⟨(Commute.one_left _).sub_left (h.Kp σ (n + 1) i ne _ _ le_rfl li).symm, (Commute.one_left _).sub_left (h.pp σ true i (n + 1) ne.symm _ _ li le_rfl)⟩

/-- **One time for ever, with no upper limit on any energy.** Waves come in for ever, as many of them as the volume has room for. Each is quiet when it comes in, and the coupling is below one.
    Then for every solution there is one number Λ with this. The state stays bounded, and the energy of all waves and of the matter on it dies out. Wave i leaves its quiet
    state by at most Λ/(S i)^(11/24) at all later sizes. And every quantity A that Schrödinger's equation carries along has a mean that goes to a limit, in the growing part
    x + i y and in the shrinking part x - i y. -/
theorem one_time (h : U.Holds) (c : coupling U < 1) (R : U.Run o x y) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ (∀ n, o ≤ n → ∀ s ∈ U.D n, ‖x s‖ + ‖y s‖ ≤ Λ ∧ ‖U.T n s (x s)‖ ≤ Λ * s ^ (-(11 / 12) : ℝ)) ∧
      (∀ σ n i, o ≤ n → i ≤ n → ∀ s ∈ U.D n, ‖(1 - U.p σ i s) (side x y σ s)‖ ≤ Λ * U.S i ^ (-(11 / 24) : ℝ)) ∧
      ∀ σ A a γ m, Notices U σ A a γ m → ∃ L : ℂ, ∀ n, o ≤ n → m ≤ n → ∀ s ∈ U.D n, ‖inner ℂ (side x y σ s) (A s (side x y σ s)) - L‖ ≤ Λ * a * (γ * s ^ (-(1 / 4) : ℝ) + s ^ (-(11 / 12) : ℝ)) := by
  obtain ⟨N, D, u⟩ := for_all h c R
  obtain ⟨B, B0, b⟩ := size_stays h R u
  obtain ⟨Λ₀, Λ0, lim⟩ := means h R u B0 b
  have D0 := (u 0).D0
  have e0 := h.e0; have S0 := h.S0; have r0 := h.r0; have So := h.Sp o
  set G := U.e * (2 + 4 * (U.e / U.S 0) + 2 * U.r) + 1 with hG
  have G0 : 0 ≤ G := by positivity
  set W₀ := Real.sqrt (2 * (Λ₀ * G)) + B * U.S o ^ (11 / 24 : ℝ) with hW
  have W0 : 0 ≤ W₀ := by positivity
  have aD : ∀ n, U.S n ∈ U.D n := fun n => ⟨le_rfl, h.mono (Nat.le_succ n)⟩
  refine ⟨B + D + W₀ + Λ₀, by positivity, fun n l s hs => ⟨?_, ?_⟩, fun σ n i l il s hs => ?_, fun σ A a γ m f => ?_⟩
  · linarith [b n l s hs]
  · have p := h.pos hs.1
    have z := Real.rpow_nonneg p.le (-(11 / 12) : ℝ)
    have e : s ^ (1 / 12 : ℝ) / s = s ^ (-(11 / 12) : ℝ) := by nth_rw 2 [← Real.rpow_one s]; rw [← Real.rpow_sub p]; norm_num
    calc _ ≤ D * s ^ (1 / 12 : ℝ) / s := (u (n + 1)).one n l (Nat.lt_succ_self n) s hs
      _ = D * s ^ (-(11 / 12) : ℝ) := by rw [← e]; ring
      _ ≤ _ := by gcongr; linarith
  · have Si := h.Sp i
    have z := Real.rpow_pos_of_pos Si (-(11 / 24) : ℝ)
    have a := (h.quiet σ i s (h.into il hs)).asks
    have f := asks_wave h σ i
    suffices H : ‖(1 - U.p σ i s) (side x y σ s)‖ ≤ W₀ * U.S i ^ (-(11 / 24) : ℝ) from H.trans (by gcongr; linarith)
    rcases le_or_gt i o with io | io
    · have k1 : ‖(1 - U.p σ i s) (side x y σ s)‖ ≤ B := by
        have := f.size n il s hs (side x y σ s)
        rw [one_mul] at this
        exact this.trans ((side_le x y σ s).trans (b n l s hs))
      have k2 : U.S i ^ (11 / 24 : ℝ) ≤ U.S o ^ (11 / 24 : ℝ) := Real.rpow_le_rpow Si.le (h.mono io) (by norm_num)
      have k3 : U.S i ^ (11 / 24 : ℝ) * U.S i ^ (-(11 / 24) : ℝ) = 1 := by rw [rj Si (c := 0) (by norm_num), Real.rpow_zero]
      calc _ ≤ B * (U.S i ^ (11 / 24 : ℝ) * U.S i ^ (-(11 / 24) : ℝ)) := by rw [k3, mul_one]; exact k1
        _ ≤ B * (U.S o ^ (11 / 24 : ℝ) * U.S i ^ (-(11 / 24) : ℝ)) := by gcongr
        _ = B * U.S o ^ (11 / 24 : ℝ) * U.S i ^ (-(11 / 24) : ℝ) := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      obtain ⟨L, hL⟩ := lim σ _ _ _ _ f
      -- at its arrival the wave is quiet
      obtain ⟨qx, qy⟩ := still h R (show o ≤ j by omega) (j + 1) (Nat.lt_succ_self j) _ (at_door h j).1
      have pd : U.p σ (j + 1) (U.S (j + 1)) = U.door (j + 1) := by cases σ; exacts [h.same (j + 1), rfl]
      have z0 : (1 - U.p σ (j + 1) (U.S (j + 1))) (side x y σ (U.S (j + 1))) = 0 := by
        rw [pd]; simp [side, qx, qy]
      have h1 := hL (j + 1) (by omega) le_rfl _ (aD (j + 1))
      rw [z0, inner_zero_right, zero_sub, norm_neg] at h1
      have h2 := hL n l il s hs
      set w := side x y σ s with hw
      set q := 1 - U.p σ (j + 1) s with hq
      have hh : inner ℂ w (q w) = inner ℂ (q w) (q w) := by
        have aq : q.IsSymmetric := fun u v => by simp only [hq, LinearMap.sub_apply, Module.End.one_apply, inner_sub_left, inner_sub_right, a.sym u v]
        have iq : q * q = q := by
          have := a.idem
          calc _ = 1 - U.p σ (j + 1) s - U.p σ (j + 1) s + U.p σ (j + 1) s * U.p σ (j + 1) s := by rw [hq]; noncomm_ring
            _ = _ := by rw [this, hq]; abel
        rw [aq w (q w), ← Module.End.mul_apply, iq]
      have nn : ‖q w‖ ^ 2 = ‖inner ℂ w (q w)‖ := by rw [hh, self]
      set g := U.e * U.S (j + 1) ^ (-(2 / 3) : ℝ) * (2 + 4 * (U.e / U.S 0) + 2 * U.r) with hg
      have g0 : 0 ≤ g := by have := Real.rpow_nonneg Si.le (-(2 / 3) : ℝ); positivity
      have li := h.into il hs
      have m1 : err g s ≤ err g (U.S (j + 1)) := by
        unfold err
        exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos Si li (by norm_num)) g0) (Real.rpow_le_rpow_of_nonpos Si li (by norm_num))
      have m2 : err g (U.S (j + 1)) = G * U.S (j + 1) ^ (-(11 / 12) : ℝ) := by
        have : U.S (j + 1) ^ (-(2 / 3) : ℝ) * U.S (j + 1) ^ (-(1 / 4) : ℝ) = U.S (j + 1) ^ (-(11 / 12) : ℝ) := by rw [rj Si rfl]; norm_num
        unfold err; rw [hg, hG, ← this]; ring
      have m3 : ‖q w‖ ^ 2 ≤ 2 * (Λ₀ * G) * U.S (j + 1) ^ (-(11 / 12) : ℝ) := by
        rw [nn]
        calc _ = ‖(inner ℂ w (q w) - L) + L‖ := by rw [sub_add_cancel]
          _ ≤ Λ₀ * 1 * err g s + Λ₀ * 1 * err g (U.S (j + 1)) := (norm_add_le _ _).trans (add_le_add h2 h1)
          _ ≤ Λ₀ * 1 * err g (U.S (j + 1)) + Λ₀ * 1 * err g (U.S (j + 1)) := by gcongr
          _ = _ := by rw [m2]; ring
      have m4 : (U.S (j + 1) ^ (-(11 / 24) : ℝ)) ^ 2 = U.S (j + 1) ^ (-(11 / 12) : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul Si.le]; norm_num
      have m5 : ‖q w‖ ≤ Real.sqrt (2 * (Λ₀ * G)) * U.S (j + 1) ^ (-(11 / 24) : ℝ) := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [mul_pow, m4, Real.sq_sqrt (by positivity)]; exact m3
      refine m5.trans ?_
      gcongr; exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨L, hL⟩ := lim σ A a γ m f
    have a0 := f.a0; have γ0 := f.γ0
    refine ⟨L, fun n l1 l2 s hs => (hL n l1 l2 s hs).trans ?_⟩
    have p := h.pos hs.1
    change Λ₀ * a * (γ * s ^ (-(1 / 4) : ℝ) + s ^ (-(11 / 12) : ℝ)) ≤ _
    gcongr; linarith

#print axioms out
#print axioms settles
#print axioms means
#print axioms asks_wave
#print axioms one_time
end Limitless
