import Matter

/- What every wave costs: how much it can add, over all later sizes, to the
   distance between a solution and the trial solution. -/
namespace Toll
open Filter Topology Complex Quiet Crowd Entry Ahead Matter

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {w : Sky} {h p : ℕ → Module.End ℂ F} {H : F →L[ℂ] F} {N : ℕ} {g : ℝ → F}

/-- An upper bound for the share of wave j, which only needs its share at the entry. -/
noncomputable def bar (w : Sky) (j : ℕ) (s : ℝ) : ℝ := w.first j * w.S j ^ (2 * w.q - w.r) * s ^ (w.r - 2 * w.q)

theorem first_nonneg (j : ℕ) : 0 ≤ w.first j := Sky.part_nonneg le_rfl
theorem bar_nonneg {j : ℕ} {s : ℝ} (s0 : 0 < s) : 0 ≤ bar w j s := by
  have := first_nonneg (w := w) j
  have := Real.rpow_nonneg (Sky.late (w := w) (le_refl (w.S j))).le (2 * w.q - w.r)
  have := Real.rpow_nonneg s0.le (w.r - 2 * w.q)
  unfold bar; positivity

theorem bar_entry (j : ℕ) : bar w j (w.S j) = w.first j := by
  have S0 : 0 < w.S j := Sky.late le_rfl
  rw [bar, mul_assoc, ← Real.rpow_add S0]; simp

theorem bar_le {j : ℕ} {s : ℝ} (hs : w.S j ≤ s) : bar w j s ≤ w.first j := by
  have S0 : 0 < w.S j := Sky.late le_rfl
  have γ := Sky.γ0 (w := w)
  rw [← bar_entry (w := w) j]
  have : 0 ≤ w.first j * w.S j ^ (2 * w.q - w.r) := mul_nonneg (first_nonneg j) (Real.rpow_nonneg S0.le _)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos S0 hs (by linarith)) this

/-- What is left of the cost of wave j at the size s. -/
noncomputable def lose (w : Sky) (j : ℕ) (s : ℝ) : ℝ := (2 * w.q + 2) / (2 * w.q - w.r) * bar w j s
noncomputable def err (w : Sky) (j : ℕ) (s : ℝ) : ℝ :=
  9 * w.k / (3 * w.q - 2 * w.r - 1) * (w.first j * w.S j ^ (2 * w.q - w.r)) ^ 2 * s ^ (-(3 * w.q - 2 * w.r - 1)) + 3 / 2 * (w.q + 1) / (2 * w.q - w.r) * bar w j s
/-- The same for the matter, with the norm M of its energy, and for a further
    disturbance of the size A s^(-m). -/
noncomputable def loseH (w : Sky) (M A m s : ℝ) : ℝ := M * w.b₃ s + 2 * A / (m - 1) * s ^ (-(m - 1))
noncomputable def errH (w : Sky) (M A m s : ℝ) : ℝ := M ^ 2 / (2 * w.k ^ 3 * (3 * w.q - 1)) * s ^ (-(3 * w.q - 1)) + 1 / 2 * M * w.b₃ s + A / (m - 1) * s ^ (-(m - 1))

theorem lose_nonneg {j : ℕ} {s : ℝ} (s0 : 0 < s) : 0 ≤ lose w j s := by
  have := bar_nonneg (w := w) (j := j) s0
  have := Sky.γ0 (w := w)
  have := Sky.q0 (w := w)
  unfold lose; positivity

theorem err_nonneg {j : ℕ} {s : ℝ} (s0 : 0 < s) : 0 ≤ err w j s := by
  have := bar_nonneg (w := w) (j := j) s0
  have := Sky.γ0 (w := w)
  have := Sky.q0 (w := w)
  have := w.k0
  have a : 0 < 3 * w.q - 2 * w.r - 1 := by have := w.fast; linarith
  have := Real.rpow_nonneg s0.le (-(3 * w.q - 2 * w.r - 1))
  unfold err; positivity

theorem loseH_nonneg {M A m s : ℝ} (M0 : 0 ≤ M) (A0 : 0 ≤ A) (m1 : 1 < m) (s0 : 0 < s) : 0 ≤ loseH w M A m s := by
  have := (Sky.b_pos (w := w) s0).2.2
  have := Real.rpow_nonneg s0.le (-(m - 1))
  have : 0 < m - 1 := by linarith
  unfold loseH; positivity

theorem errH_nonneg {M A m s : ℝ} (M0 : 0 ≤ M) (A0 : 0 ≤ A) (m1 : 1 < m) (s0 : 0 < s) : 0 ≤ errH w M A m s := by
  have := (Sky.b_pos (w := w) s0).2.2
  have := Real.rpow_nonneg s0.le (-(m - 1))
  have := Real.rpow_nonneg s0.le (-(3 * w.q - 1))
  have : 0 < m - 1 := by linarith
  have : 0 < 3 * w.q - 1 := by have := Sky.q0 (w := w); linarith
  have := w.k0
  unfold errH; positivity

/-- The reserves shrink exactly as fast as the bounds require. -/
theorem lose_moves (j : ℕ) {s : ℝ} (s0 : 0 < s) : HasDerivAt (lose w j) (-((2 * w.q + 2) / s * bar w j s)) s := by
  have γ := Sky.γ0 (w := w)
  refine ((Sky.fall (C := w.first j * w.S j ^ (2 * w.q - w.r)) (p := w.r - 2 * w.q) s0).const_mul ((2 * w.q + 2) / (2 * w.q - w.r))).congr_deriv ?_
  rw [show w.first j * w.S j ^ (2 * w.q - w.r) * s ^ (w.r - 2 * w.q) = bar w j s from rfl]
  field_simp; ring

theorem err_moves (j : ℕ) {s : ℝ} (s0 : 0 < s) : HasDerivAt (err w j) (-(9 * w.pace s * bar w j s ^ 2 + 3 / 2 * (w.q + 1) / s * bar w j s)) s := by
  have γ := Sky.γ0 (w := w)
  have a : 0 < 3 * w.q - 2 * w.r - 1 := by have := w.fast; linarith
  have d1 := Sky.fall (C := 9 * w.k / (3 * w.q - 2 * w.r - 1) * (w.first j * w.S j ^ (2 * w.q - w.r)) ^ 2) (p := -(3 * w.q - 2 * w.r - 1)) s0
  have d2 := (Sky.fall (C := w.first j * w.S j ^ (2 * w.q - w.r)) (p := w.r - 2 * w.q) s0).const_mul (3 / 2 * (w.q + 1) / (2 * w.q - w.r))
  refine (d1.add d2).congr_deriv ?_
  have e : s ^ (-(3 * w.q - 2 * w.r - 1)) = s ^ w.q * (s ^ (w.r - 2 * w.q)) ^ 2 * s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul s0.le, ← Real.rpow_add s0]
    nth_rewrite 3 [← Real.rpow_one s]
    rw [← Real.rpow_add s0]; congr 1; push_cast; ring
  rw [e, bar, Sky.pace, show (w.r - 2 * w.q) * (w.first j * w.S j ^ (2 * w.q - w.r) * s ^ (w.r - 2 * w.q)) / s = -((2 * w.q - w.r) * (w.first j * w.S j ^ (2 * w.q - w.r) * s ^ (w.r - 2 * w.q)) / s) by ring]
  generalize w.first j * w.S j ^ (2 * w.q - w.r) = X
  generalize s ^ (w.r - 2 * w.q) = Y
  generalize s ^ w.q = Z
  have γ' := γ.ne'
  have a' := a.ne'
  generalize 2 * w.q - w.r = G at *
  generalize 3 * w.q - 2 * w.r - 1 = G' at *
  field_simp; ring

theorem loseH_moves {M A m : ℝ} (m1 : 1 < m) {s : ℝ} (s0 : 0 < s) : HasDerivAt (loseH w M A m) (-(2 * w.q * w.b₃ s / s * M + 2 * A * s ^ (-m))) s := by
  have : 0 < m - 1 := by linarith
  refine (((b₃_moves (w := w) s0).const_mul M).add (Sky.fall (C := 2 * A / (m - 1)) (p := -(m - 1)) s0)).congr_deriv ?_
  have e : s ^ (-(m - 1)) = s ^ (-m) * s := by
    nth_rewrite 3 [← Real.rpow_one s]
    rw [← Real.rpow_add s0]; congr 1; ring
  rw [e]; field_simp; ring

theorem errH_moves {M A m : ℝ} (m1 : 1 < m) {s : ℝ} (s0 : 0 < s) :
    HasDerivAt (errH w M A m) (-(1 / 2 * w.pace s * (w.b₃ s * M) ^ 2 + w.q * w.b₃ s / s * M + A * s ^ (-m))) s := by
  have m0 : 0 < m - 1 := by linarith
  have a : 0 < 3 * w.q - 1 := by have := Sky.q0 (w := w); linarith
  have k0 := w.k0
  refine (((Sky.fall (C := M ^ 2 / (2 * w.k ^ 3 * (3 * w.q - 1))) (p := -(3 * w.q - 1)) s0).add ((b₃_moves (w := w) s0).const_mul (1 / 2 * M))).add (Sky.fall (C := A / (m - 1)) (p := -(m - 1)) s0)).congr_deriv ?_
  have e : s ^ (-(m - 1)) = s ^ (-m) * s := by
    nth_rewrite 3 [← Real.rpow_one s]
    rw [← Real.rpow_add s0]; congr 1; ring
  have e' : s ^ (-(3 * w.q - 1)) = s ^ w.q * (s ^ (-2 * w.q)) ^ 2 * s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul s0.le, ← Real.rpow_add s0]
    nth_rewrite 3 [← Real.rpow_one s]
    rw [← Real.rpow_add s0]; congr 1; push_cast; ring
  rw [e, e', Sky.pace, Sky.b₃]
  field_simp; ring

/-- The first n waves have entered. -/
theorem first_waves (st : Stage h p H N) {n : ℕ} (hn : n < N) {s : ℝ} (hs : w.S n ≤ s) :
    (∀ j < n + 1, 0 ≤ w.β s j) ∧ (∀ j < n + 1, 0 < (w.z j s).re) ∧ Waves h p (n + 1) ∧ 0 < s :=
  ⟨fun j _ => Sky.β_pos (Sky.late hs) j, fun j hj => w.z0 j s ((w.mono (Nat.lt_succ_iff.mp hj)).trans hs), st.waves.less hn, Sky.late hs⟩

/-- The bounds for the shares of the first waves, and for their squares. -/
noncomputable def bars (w : Sky) (n : ℕ) (s : ℝ) : ℝ := ∑ j ∈ Finset.range (n + 1), bar w j s
noncomputable def bars₂ (w : Sky) (n : ℕ) (s : ℝ) : ℝ := ∑ j ∈ Finset.range (n + 1), bar w j s ^ 2

theorem squares_le {n : ℕ} {s : ℝ} (hs : w.S n ≤ s) : squares (w.b₁ s) (w.β s) (fun j => w.z j s) (n + 1) ≤ bars₂ w n s :=
  Finset.sum_le_sum fun j hj => by
    have l : w.S j ≤ s := (w.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hs
    exact pow_le_pow_left₀ (Sky.part_nonneg l) (Sky.part_le l) 2

/-- The square of the energy along the trial solution. -/
theorem full_full (st : Stage h p H N) (tr : Rest w h p H N g) {n : ℕ} (hn : n < N) {s : ℝ} (hs : w.S n ≤ s) :
    ‖full w h p H (n + 1) s (full w h p H (n + 1) s (g s))‖ ≤ (36 * bars₂ w n s + 2 * (w.b₃ s * ‖H‖) ^ 2) * ‖g s‖ := by
  obtain ⟨β0, z0, W, s0⟩ := first_waves (w := w) st hn hs
  have S0s : w.S 0 ≤ s := (w.mono (Nat.zero_le n)).trans hs
  have α0 := (Sky.b_pos (w := w) s0).1
  have b0 := (Sky.b_pos (w := w) s0).2.2
  have hb : ∀ j < n + 1, Bell (h j) (p j) (w.z j s) (g s) := fun j hj => tr.bell j (lt_of_lt_of_le hj hn) s S0s
  have t := twice (z := fun j => w.z j s) α0 β0 z0 hb W (n + 1) le_rfl
  have o := spread (z := fun j => w.z j s) α0 β0 z0 hb W (n + 1) le_rfl
  have q := squares_le hs
  set T := squares (w.b₁ s) (w.β s) (fun j => w.z j s) (n + 1) with hT
  set M := all h p (w.b₁ s) (w.β s) (fun j => w.z j s) (n + 1) with hM
  have T0 : 0 ≤ T := squares_nonneg _
  have c : ∀ x, M (H x) = H (M x) := fun x => of_all (A := H) (fun j hj => st.free j hj) hn _ _ _ x
  have f : ∀ x, full w h p H (n + 1) s x = M x + ((w.b₃ s : ℝ) : ℂ) • H x := fun x => rfl
  have e : full w h p H (n + 1) s (full w h p H (n + 1) s (g s)) = M (M (g s)) + (2 * ((w.b₃ s : ℝ) : ℂ)) • H (M (g s)) + ((w.b₃ s : ℝ) : ℂ) • ((w.b₃ s : ℝ) : ℂ) • H (H (g s)) := by
    rw [f, f, map_add, map_add, map_smul, map_smul, c]; module
  have nb : ‖((w.b₃ s : ℝ) : ℂ)‖ = w.b₃ s := by rw [norm_real, Real.norm_of_nonneg b0]
  have n2 : ‖(2 * ((w.b₃ s : ℝ) : ℂ)) • H (M (g s))‖ ≤ 2 * (w.b₃ s * ‖H‖) * ‖M (g s)‖ := by
    rw [norm_smul, norm_mul, nb, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc 2 * w.b₃ s * ‖H (M (g s))‖ ≤ 2 * w.b₃ s * (‖H‖ * ‖M (g s)‖) := by gcongr; exact H.le_opNorm _
      _ = _ := by ring
  have n3 : ‖((w.b₃ s : ℝ) : ℂ) • ((w.b₃ s : ℝ) : ℂ) • H (H (g s))‖ ≤ (w.b₃ s * ‖H‖) ^ 2 * ‖g s‖ := by
    rw [norm_smul, norm_smul, nb]
    calc w.b₃ s * (w.b₃ s * ‖H (H (g s))‖) ≤ w.b₃ s * (w.b₃ s * (‖H‖ * (‖H‖ * ‖g s‖))) := by
          gcongr; exact (H.le_opNorm _).trans (by gcongr; exact H.le_opNorm _)
      _ = _ := by ring
  have B0 : 0 ≤ w.b₃ s * ‖H‖ := by positivity
  set B := w.b₃ s * ‖H‖ with hB
  have g0 := norm_nonneg (g s)
  -- the product of the two is at most the sum of the squares
  have mg : ‖M (g s)‖ ≤ Real.sqrt (2 * T) * ‖g s‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact o
  have am : 2 * B * Real.sqrt (2 * T) ≤ B ^ 2 + 2 * T := by
    have := two_mul_le_add_sq B (Real.sqrt (2 * T))
    rwa [Real.sq_sqrt (by positivity)] at this
  rw [e]
  calc _ ≤ ‖M (M (g s))‖ + ‖(2 * ((w.b₃ s : ℝ) : ℂ)) • H (M (g s))‖ + ‖((w.b₃ s : ℝ) : ℂ) • ((w.b₃ s : ℝ) : ℂ) • H (H (g s))‖ := norm_add₃_le
    _ ≤ 34 * T * ‖g s‖ + 2 * B * (Real.sqrt (2 * T) * ‖g s‖) + B ^ 2 * ‖g s‖ := by
        refine add_le_add (add_le_add t (n2.trans ?_)) n3
        gcongr
    _ = (34 * T + 2 * B * Real.sqrt (2 * T) + B ^ 2) * ‖g s‖ := by ring
    _ ≤ (36 * bars₂ w n s + 2 * B ^ 2) * ‖g s‖ := mul_le_mul_of_nonneg_right (by linarith) g0

/-- What the growth of the universe does to the energy along the trial solution. -/
theorem drift_le (st : Stage h p H N) (tr : Rest w h p H N g) {n : ℕ} (hn : n < N) {s : ℝ} (hs : w.S n ≤ s) :
    ‖drift w h p H (n + 1) s (g s)‖ ≤ (3 / 2 * (2 * w.q + 2) / s * bars w n s + 2 * w.q * w.b₃ s / s * ‖H‖) * ‖g s‖ := by
  obtain ⟨β0, z0, W, s0⟩ := first_waves (w := w) st hn hs
  have S0s : w.S 0 ≤ s := (w.mono (Nat.zero_le n)).trans hs
  have b0 := (Sky.b_pos (w := w) s0).2.2
  have α0 := (Sky.b_pos (w := w) s0).1
  have q0 := Sky.q0 (w := w)
  have γ := Sky.γ0 (w := w)
  rw [drift_at, add_mul (3 / 2 * (2 * w.q + 2) / s * bars w n s)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg, bars, Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have jn := Finset.mem_range.mp hj
    have l : w.S j ≤ s := (w.mono (Nat.lt_succ_iff.mp jn)).trans hs
    have β' := β0 j jn
    have a := act_norm (W.one j jn) (α := (2 * w.q + 2) * w.b₁ s / s) (β := (2 * w.q - w.r) * w.β s j / s) (by positivity) (by positivity) (z0 j jn) (tr.bell j (lt_of_lt_of_le jn hn) s S0s)
    have lo : share ((2 * w.q + 2) * w.b₁ s / s) ((2 * w.q - w.r) * w.β s j / s) (w.z j s) ≤ (2 * w.q + 2) / s * bar w j s :=
      (Sky.loss_bounds l).2.trans (by gcongr; exact Sky.part_le l)
    have s2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have br := bar_nonneg (w := w) (j := j) s0
    refine a.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc Real.sqrt 2 * share ((2 * w.q + 2) * w.b₁ s / s) ((2 * w.q - w.r) * w.β s j / s) (w.z j s) ≤ 3 / 2 * ((2 * w.q + 2) / s * bar w j s) := by
          refine mul_le_mul s2 lo (share_nonneg (by positivity) (by positivity) (z0 j jn)) (by norm_num)
      _ = _ := by ring
  · rw [norm_smul, norm_real, Real.norm_eq_abs, show -2 * w.q * w.b₃ s / s = -(2 * w.q * w.b₃ s / s) by ring, abs_neg, abs_of_nonneg (by positivity), mul_assoc (2 * w.q * w.b₃ s / s)]
    exact mul_le_mul_of_nonneg_left (H.le_opNorm _) (by positivity)

/-- **What the trial solution misses**, times the pace, is what the reserves lose. -/
theorem miss_le (st : Stage h p H N) (tr : Rest w h p H N g) {n : ℕ} (hn : n < N) {s : ℝ} (hs : w.S n ≤ s) :
    w.pace s * ‖miss w h p H g n s‖ ≤ ((9 * w.pace s * bars₂ w n s + 3 / 2 * (w.q + 1) / s * bars w n s) + (1 / 2 * w.pace s * (w.b₃ s * ‖H‖) ^ 2 + w.q * w.b₃ s / s * ‖H‖)) * ‖g s‖ := by
  have s0 : 0 < s := Sky.late hs
  have P := pace_pos (w := w) s0
  have a := full_full st tr hn hs
  have b := drift_le st tr hn hs
  have c : ‖I / (2 * ((w.pace s : ℝ) : ℂ))‖ = 1 / (2 * w.pace s) := by
    rw [norm_div, norm_I, norm_mul, norm_real, Real.norm_of_nonneg P.le]; norm_num
  have m : ‖miss w h p H g n s‖ ≤ 1 / 4 * ((36 * bars₂ w n s + 2 * (w.b₃ s * ‖H‖) ^ 2) * ‖g s‖) + 1 / (2 * w.pace s) * ((3 / 2 * (2 * w.q + 2) / s * bars w n s + 2 * w.q * w.b₃ s / s * ‖H‖) * ‖g s‖) := by
    rw [miss, norm_smul, spin_norm, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]; gcongr
    · rw [norm_smul, c]; gcongr
  refine (mul_le_mul_of_nonneg_left m P.le).trans (le_of_eq ?_)
  field_simp; ring

#print axioms lose_moves
#print axioms err_moves
#print axioms loseH_moves
#print axioms errH_moves
#print axioms full_full
#print axioms drift_le
#print axioms miss_le
end Toll
