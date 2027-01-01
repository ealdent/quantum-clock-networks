import Circle

/- **One bound for all later sizes**, for every solution and with no upper limit on any energy. -/
namespace Bounded
open Complex Set Filter Topology Fields Budget Hush Realm Follow Driven Single Heavier Circle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {U : World E} {o M : ℕ} {x y : ℝ → E} {N N₂ D : ℝ}

/-- **The coupling of the waves.** e ν is the energy of all quiet waves relative to the background. -/
noncomputable def coupling (U : World E) : ℝ := U.e * U.ν * ((432 * U.c + 180) * (2 * U.k * U.e + U.r + 2) + 3 / 2)

theorem coupling0 (h : U.Holds) : 0 ≤ coupling U := by
  have := h.e0; have := h.ν0; have := h.c0; have := h.k0; have := h.r0
  unfold coupling; positivity

/-- The bound improves. -/
theorem better (h : U.Holds) (R : U.Run o x y) (N0 : 0 ≤ N) (size : ∀ n, o ≤ n → ∀ s ∈ U.D n, ‖x s‖ + ‖y s‖ ≤ N * s ^ (1 / 12 : ℝ)) (N20 : 0 ≤ N₂) (size₂ : ∀ n, o ≤ n → ∀ s ∈ U.D n, ‖U.H (x s)‖ ≤ N₂ * s ^ (1 / 12 : ℝ)) :
    ∃ G, 0 ≤ G ∧ ∀ M D, Under U o M x y N D → Under U o M x y N (coupling U * D + G) := by
  obtain ⟨a, b, a0, b0, H⟩ := each h R N0 size
  have e0 := h.e0; have ν0 := h.ν0; have c0 := h.c0; have k0 := h.k0; have r0 := h.r0; have S0 := h.S0
  have P0 : ∀ D, 0 ≤ D → 0 ≤ push U N D := fun D D0 => push0 h N0 D0
  have t0 : ∀ D, 0 ≤ D → 0 ≤ total U N N₂ D (a + 3 * push U N D) (b + 6 * U.e * (U.c * (a + 3 * push U N D) + push U N D)) := fun D D0 => by
    have := P0 D D0; unfold total; positivity
  have e : ∀ D, total U N N₂ D (a + 3 * push U N D) (b + 6 * U.e * (U.c * (a + 3 * push U N D) + push U N D)) =
      coupling U * D + total U N N₂ 0 (a + 3 * push U N 0) (b + 6 * U.e * (U.c * (a + 3 * push U N 0) + push U N 0)) := fun D => by
    unfold total coupling push; ring
  refine ⟨_, t0 0 le_rfl, fun M D u => ?_⟩
  have P := P0 D u.D0
  have w := fun n l lM s hs => whole (n := n) (s := s) (a := a + 3 * push U N D) (b := b + 6 * U.e * (U.c * (a + 3 * push U N D) + push U N D)) h u N20 size₂ (by positivity) (by positivity) l lM hs
    (fun i hi => (H M D u n i l lM hi s hs).1) (fun i hi => (H M D u n i l lM hi s hs).2)
  rw [← e]
  exact ⟨N0, t0 D u.D0, size, fun n l lM s hs => (w n l lM s hs).1, fun n l lM s hs => (w n l lM s hs).2⟩

/-- Up to any arrival there is some bound, because only finitely many waves have come in. -/
theorem some_bound (h : U.Holds) (R : U.Run o x y) (N0 : 0 ≤ N) (size : ∀ n, o ≤ n → ∀ s ∈ U.D n, ‖x s‖ + ‖y s‖ ≤ N * s ^ (1 / 12 : ℝ)) (M : ℕ) : ∃ D, Under U o M x y N D := by
  have S0 := h.S0; have k0 := h.k0; have r0 := h.r0
  have one : ∀ n, ∃ C, 0 ≤ C ∧ (o ≤ n → ∀ s ∈ U.D n, ‖U.T n s (x s)‖ ≤ C ∧ ‖U.T' n s (x s)‖ ≤ C) := fun n => by
    by_cases l : o ≤ n
    swap
    · exact ⟨0, le_rfl, fun c => absurd c l⟩
    have Sn := R.solves n l
    have bd : ∀ {A A' : ℝ → Op E}, Moves (U.V n) (U.D n) A A' → ∃ C, 0 ≤ C ∧ ∀ s ∈ U.D n, ‖A s (x s)‖ ≤ C := fun {A A'} m => by
      have c : ContinuousOn (fun s => A s (x s)) (U.D n) := fun s hs => ((m x Sn.x_in _ Sn.first).2 s hs).continuousWithinAt
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn c
      exact ⟨max C 0, le_max_right _ _, fun s hs => (hC s hs).trans (le_max_left _ _)⟩
    obtain ⟨C₁, C10, h1⟩ := bd (h.mT n)
    obtain ⟨C₂, C20, h2⟩ := bd (h.mH n)
    have hW : ∀ i, ∃ C, 0 ≤ C ∧ (i ≤ n → ∀ s ∈ U.D n, ‖U.W i s (x s)‖ ≤ C) := fun i => by
      by_cases li : i ≤ n
      · obtain ⟨C, C0, hC⟩ := bd (h.mW n i li); exact ⟨C, C0, fun _ => hC⟩
      · exact ⟨0, le_rfl, fun c => absurd c li⟩
    choose B B0 hB using hW
    have BB : 0 ≤ ∑ i ∈ Finset.range (n + 1), B i := Finset.sum_nonneg fun i _ => B0 i
    refine ⟨C₁ + (U.r / U.S 0 * ∑ i ∈ Finset.range (n + 1), B i + 2 / U.S 0 * (1 / (U.k * U.S 0) ^ 2) * C₂), by positivity, fun _ s hs => ⟨(h1 s hs).trans (le_add_of_nonneg_right (by positivity)), ?_⟩⟩
    have p := h.pos hs.1
    have s0 : U.S 0 ≤ s := (h.S_ge n).trans hs.1
    obtain ⟨b1, b2⟩ := h.b_le s0
    have e : U.T' n s (x s) = ∑ i ∈ Finset.range (n + 1), U.K' i s (x s) + (U.b' s : ℂ) • U.H (x s) := by simp [World.T', LinearMap.sum_apply]
    have nb : ‖(U.b' s : ℂ)‖ ≤ 2 / U.S 0 * (1 / (U.k * U.S 0) ^ 2) := by
      rw [norm_real, World.b', neg_mul, norm_neg, Real.norm_of_nonneg (by positivity)]; gcongr
    have t1 : ‖∑ i ∈ Finset.range (n + 1), U.K' i s (x s)‖ ≤ U.r / U.S 0 * ∑ i ∈ Finset.range (n + 1), B i := by
      rw [Finset.mul_sum]
      refine norm_sum_le_of_le _ fun i hi => ?_
      have li : i ≤ n := by have := Finset.mem_range.mp hi; omega
      have := B0 i
      calc _ ≤ _ := h.more' i s (h.into li hs) (x s)
        _ ≤ _ := by have := hB i li s hs; gcongr
    have t2 : ‖(U.b' s : ℂ) • U.H (x s)‖ ≤ 2 / U.S 0 * (1 / (U.k * U.S 0) ^ 2) * C₂ := by
      rw [norm_smul]; exact mul_le_mul nb (h2 s hs) (norm_nonneg _) (by positivity)
    rw [e]
    exact (norm_add_le _ _).trans ((add_le_add t1 t2).trans (le_add_of_nonneg_left C10))
  choose C C0 hC using one
  have z := Real.rpow_pos_of_pos S0 (1 / 12 : ℝ)
  set Z : ℕ → ℝ := fun n => C n * (U.S (n + 1) + U.S (n + 1) ^ 2) / U.S 0 ^ (1 / 12 : ℝ) with hZ
  have Z0 : ∀ n, 0 ≤ Z n := fun n => by have := C0 n; have := h.Sp (n + 1); simp only [hZ]; positivity
  have ZD : ∀ n, n < M → Z n ≤ ∑ n ∈ Finset.range M, Z n := fun n l => Finset.single_le_sum (fun i _ => Z0 i) (Finset.mem_range.mpr l)
  have D0 : 0 ≤ ∑ n ∈ Finset.range M, Z n := Finset.sum_nonneg fun n _ => Z0 n
  have key : ∀ n, o ≤ n → n < M → ∀ s ∈ U.D n, C n * (s + s ^ 2) ≤ (∑ n ∈ Finset.range M, Z n) * s ^ (1 / 12 : ℝ) := fun n l lM s hs => by
    have p := h.pos hs.1
    have c := C0 n
    have s0 : U.S 0 ≤ s := (h.S_ge n).trans hs.1
    have t1 : U.S 0 ^ (1 / 12 : ℝ) ≤ s ^ (1 / 12 : ℝ) := Real.rpow_le_rpow S0.le s0 (by norm_num)
    have s1 := hs.2
    calc _ ≤ C n * (U.S (n + 1) + U.S (n + 1) ^ 2) := by gcongr
      _ = Z n * U.S 0 ^ (1 / 12 : ℝ) := by simp only [hZ]; field_simp
      _ ≤ _ := mul_le_mul (ZD n lM) t1 z.le D0
  refine ⟨∑ n ∈ Finset.range M, Z n, N0, D0, size, fun n l lM s hs => ?_, fun n l lM s hs => ?_⟩
  · have p := h.pos hs.1
    have := key n l lM s hs
    have := C0 n
    rw [le_div_iff₀ p]
    calc _ ≤ C n * s := mul_le_mul_of_nonneg_right (hC n l s hs).1 p.le
      _ ≤ C n * (s + s ^ 2) := by gcongr; nlinarith
      _ ≤ _ := by assumption
  · have p := h.pos hs.1
    have k := key n l lM s hs
    have c := C0 n
    have t0 := Real.rpow_pos_of_pos p (1 / 12 : ℝ)
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ C n * s ^ 2 := mul_le_mul_of_nonneg_right (hC n l s hs).2 (by positivity)
      _ ≤ C n * (s + s ^ 2) := by gcongr; linarith
      _ ≤ _ := k
      _ = 1 * ((∑ n ∈ Finset.range M, Z n) * s ^ (1 / 12 : ℝ)) := (one_mul _).symm
      _ ≤ (U.r + 2) * ((∑ n ∈ Finset.range M, Z n) * s ^ (1 / 12 : ℝ)) := by gcongr; linarith
      _ = _ := by ring

theorem weaker {D D' : ℝ} (h : U.Holds) (u : Under U o M x y N D) (l : D ≤ D') : Under U o M x y N D' := by
  have r0 := h.r0
  refine ⟨u.N0, u.D0.trans l, u.size, fun n l' lM s hs => (u.one n l' lM s hs).trans ?_, fun n l' lM s hs => (u.two n l' lM s hs).trans ?_⟩ <;>
  · have := h.pos hs.1; gcongr

/-- **One number for all later sizes.** If the coupling is below one, the energy of all waves on the state dies out, for ever and for every solution. -/
theorem for_all (h : U.Holds) (c : coupling U < 1) (R : U.Run o x y) : ∃ N D, ∀ M, Under U o M x y N D := by
  obtain ⟨N, N0, size⟩ := size_le h R
  obtain ⟨N₂, N20, size₂⟩ := size_le h (matter h R)
  have size₂' : ∀ n, o ≤ n → ∀ s ∈ U.D n, ‖U.H (x s)‖ ≤ N₂ * s ^ (1 / 12 : ℝ) := fun n l s hs => (le_add_of_nonneg_right (norm_nonneg _)).trans (size₂ n l s hs)
  obtain ⟨G, G0, step⟩ := better h R N0 size N20 size₂'
  have g0 := coupling0 h
  set g := coupling U with hg
  have g1 : 0 < 1 - g := by linarith
  refine ⟨N, G / (1 - g), fun M => ?_⟩
  obtain ⟨D₀, u₀⟩ := some_bound h R N0 size M
  have D00 := u₀.D0
  have L0 : 0 ≤ G / (1 - g) := by positivity
  have eL : g * (G / (1 - g)) + G = G / (1 - g) := by field_simp; ring
  have all : ∀ m : ℕ, Under U o M x y N (G / (1 - g) + g ^ m * D₀) := fun m => by
    induction m with
    | zero => exact weaker h u₀ (by rw [pow_zero, one_mul]; linarith)
    | succ m ih =>
      have := step M _ ih
      rw [show g * (G / (1 - g) + g ^ m * D₀) + G = G / (1 - g) + g ^ (m + 1) * D₀ by rw [mul_add, pow_succ]; linear_combination eL] at this
      exact this
  have lim : Tendsto (fun m : ℕ => G / (1 - g) + g ^ m * D₀) atTop (𝓝 (G / (1 - g))) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one g0 c).mul_const D₀).const_add (G / (1 - g))
  refine ⟨N0, L0, size, fun n l lM s hs => ?_, fun n l lM s hs => ?_⟩
  · exact ge_of_tendsto' ((lim.mul_const _).div_const _) fun m => (all m).one n l lM s hs
  · exact ge_of_tendsto' (((lim.const_mul _).mul_const _).div_const _) fun m => (all m).two n l lM s hs

/-- **The size of the state stays bounded for ever.** -/
theorem size_stays (h : U.Holds) (R : U.Run o x y) (u : ∀ M, Under U o M x y N D) : ∃ B, 0 ≤ B ∧ ∀ n, o ≤ n → ∀ s ∈ U.D n, ‖x s‖ + ‖y s‖ ≤ B := by
  have aD : U.S o ∈ U.D o := ⟨le_rfl, h.mono (Nat.le_succ o)⟩
  have r0 := h.r0; have D0 := (u 0).D0
  have E0 := (h.size aD x y).1
  have So := h.Sp o
  have key := fun n (l : o ≤ n) s hs => chain (U := U) (Φ := fun n => energy (U.T n) x y) (P := fun n s => ‖U.T' n s (x s)‖) (J := fun _ => 0) (μ := 0) (c := Real.sqrt (energy (U.T o) x y (U.S o))) (C := (U.r + 2) * D) (q := 11 / 12) (n₀ := o) (M := n + 1) h
    (by norm_num) (Real.sqrt_nonneg _) (by positivity) (fun _ => le_rfl)
    (fun n l _ s hs => energy_rate (fun t ht => h.symT ht) (h.mT n) (nearly (R.solves n l)) hs)
    (fun n l _ s hs => by
      have g := (h.size hs x y).2.2.1
      simp only [inner_zero_right, zero_re, mul_zero, add_zero, zero_div, neg_zero, zero_mul, zero_add]
      exact (re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right g (norm_nonneg _))))
    (fun n l lM s hs => by
      have p := h.pos hs.1
      rw [Real.rpow_zero, one_mul]
      refine ((u (n + 1)).two n l (Nat.lt_succ_self n) s hs).trans (le_of_eq ?_)
      have e : s ^ (-(11 / 12) - 1 : ℝ) = s ^ (1 / 12 : ℝ) / s ^ 2 := by rw [← Real.rpow_natCast s 2, ← Real.rpow_sub p]; norm_num
      rw [e]; ring)
    (fun n l _ => by
      obtain ⟨d1, -⟩ := at_door h n
      have q := still h R l (n + 1) (Nat.lt_succ_self n) _ d1
      have e : energy (U.T (n + 1)) x y (U.S (n + 1)) = energy (U.T n) x y (U.S (n + 1)) := by
        unfold energy
        rw [step, LinearMap.add_apply, ← add_assoc, inner_add_right _ _ (U.K (n + 1) (U.S (n + 1)) _), no_heat h q.1 q.1, add_zero]
      beta_reduce; rw [e])
    (by rw [mul_zero, Real.rpow_zero, one_mul, add_zero, Real.sq_sqrt E0]) n l (Nat.lt_succ_self n) s hs
  refine ⟨2 * (Real.sqrt (energy (U.T o) x y (U.S o)) + (U.r + 2) * D / (11 / 12) * U.S o ^ (-(11 / 12) : ℝ)), by positivity, fun n l s hs => ?_⟩
  have k := key n l s hs
  rw [neg_zero, Real.rpow_zero, mul_one] at k
  exact ((h.size hs x y).2.2.2).trans (by gcongr)

#print axioms better
#print axioms some_bound
#print axioms for_all
#print axioms size_stays
end Bounded
