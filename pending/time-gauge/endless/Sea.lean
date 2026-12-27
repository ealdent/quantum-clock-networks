import Endless
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/- Infinitely many waves. If their costs add up to a finite number, one bound
   holds for all of them together and for ever. -/
namespace Sea
open Filter Topology Complex Quiet Crowd Entry Ahead Matter Toll Endless

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {w : Sky} {h p : ℕ → Module.End ℂ F} {H : F →L[ℂ] F} {o N : ℕ} {g x y r : ℝ → F} {A m : ℝ}

/-- What wave j can add to the exponent and to the error, in terms of its share
    of the energy at its entry. -/
noncomputable def drag (w : Sky) (j : ℕ) : ℝ := (2 * w.q + 2) / (2 * w.q - w.r) * w.first j
noncomputable def toll (w : Sky) (j : ℕ) : ℝ :=
  9 * w.k / (3 * w.q - 2 * w.r - 1) * (w.first j ^ 2 * w.S j ^ (w.q + 1)) + (3 / 2 * (w.q + 1) / (2 * w.q - w.r) + 3 / 4) * w.first j

theorem lose_entry (j : ℕ) : lose w j (w.S j) = drag w j := by rw [lose, bar_entry, drag]

theorem err_entry (j : ℕ) : err w j (w.S j) + 3 / 4 * w.first j = toll w j := by
  have S0 : 0 < w.S j := Sky.late le_rfl
  have e : (w.S j ^ (2 * w.q - w.r)) ^ 2 * w.S j ^ (-(3 * w.q - 2 * w.r - 1)) = w.S j ^ (w.q + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul S0.le, ← Real.rpow_add S0]; congr 1; push_cast; ring
  rw [err, bar_entry, toll, ← e]; ring

theorem drag_nonneg (j : ℕ) : 0 ≤ drag w j := by rw [← lose_entry]; exact lose_nonneg (Sky.late le_rfl)
theorem toll_nonneg (j : ℕ) : 0 ≤ toll w j := by
  rw [← err_entry]; exact add_nonneg (err_nonneg (Sky.late le_rfl)) (mul_nonneg (by norm_num) (first_nonneg j))

theorem used_le (A0 : 0 ≤ A) (m1 : 1 < m) {n : ℕ} (hn : n < N) {t : ℝ} (ht : 0 < t) : used w ‖H‖ A m n t ≤ ∑ j ∈ Finset.range N, drag w j + loseH w ‖H‖ A m (w.S 0) := by
  refine add_le_add ?_ (by linarith [loseH_nonneg (w := w) (norm_nonneg H) A0 m1 ht])
  refine (Finset.sum_le_sum (g := fun j => drag w j) fun j _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun j _ _ => drag_nonneg j)
  rw [lose_entry]; linarith [lose_nonneg (w := w) (j := j) ht]

theorem cost_le (A0 : 0 ≤ A) (m1 : 1 < m) {n : ℕ} (hn : n < N) {t : ℝ} (ht : 0 < t) : cost w ‖H‖ A m n t ≤ ∑ j ∈ Finset.range N, toll w j + errH w ‖H‖ A m (w.S 0) := by
  refine add_le_add ?_ (by linarith [errH_nonneg (w := w) (norm_nonneg H) A0 m1 ht])
  refine (Finset.sum_le_sum (g := fun j => toll w j) fun j _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun j _ _ => toll_nonneg j)
  rw [err_entry]; linarith [err_nonneg (w := w) (j := j) ht]

theorem stage {S : ℕ → ℝ} (N : ℕ) {t : ℝ} (N0 : 0 < N) (ht : t ∈ Set.Icc (S 0) (S N)) : ∃ n < N, t ∈ Set.Icc (S n) (S (n + 1)) := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases le_total t (S n) with l | l
    · rcases Nat.eq_zero_or_pos n with z | z
      · subst z; exact ⟨0, by omega, ⟨ht.1, ht.2⟩⟩
      · obtain ⟨k, hk, hk'⟩ := ih z ⟨ht.1, l⟩
        exact ⟨k, by omega, hk'⟩
    · exact ⟨n, by omega, ⟨l, ht.2⟩⟩

/-- The same, among the stages after the start. -/
theorem later {S : ℕ → ℝ} (mono : Monotone S) (ho : S o = S 0) {N : ℕ} (oN : o < N) {t : ℝ} (ht : t ∈ Set.Icc (S 0) (S N)) : ∃ n, o ≤ n ∧ n < N ∧ t ∈ Set.Icc (S n) (S (n + 1)) := by
  obtain ⟨n, hn, h'⟩ := stage N (Nat.zero_lt_of_lt oN) ht
  rcases le_total o n with l | l
  · exact ⟨n, l, hn, h'⟩
  · rcases l.eq_or_lt with e | lt
    · exact ⟨n, e.ge, hn, h'⟩
    · have : t = S o := le_antisymm (h'.2.trans (mono lt)) (ho.le.trans ht.1)
      exact ⟨o, le_rfl, oN, ⟨this.ge, this.le.trans (mono o.le_succ)⟩⟩

theorem size_le {n : ℕ} (st : Stage h p H N) (hn : n < N) {s : ℝ} (hs : w.S n ≤ s) (light : bars w n s + w.b₃ s * ‖H‖ ≤ 1 / 2) :
    ‖x s - wave w g s‖ ≤ 2 * Real.sqrt (gap w h p H g x y n s) := by
  have l := load_low st hn (fun s => x s - wave w g s) hs light
  have : ‖x s - wave w g s‖ ^ 2 ≤ 2 ^ 2 * gap w h p H g x y n s := by
    simp only [gap, Stays.total]
    nlinarith [sq_nonneg ‖y s - rate w h p H g n s‖, sq_nonneg ‖x s - wave w g s‖]
  calc ‖x s - wave w g s‖ ≤ Real.sqrt (2 ^ 2 * gap w h p H g x y n s) := Real.le_sqrt_of_sq_le this
    _ = _ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- **One bound for any number of waves.** -/
theorem follows (st : Stage h p H N) (tr : Rest w h p H N g) (so : Solves w h p H o N x y r) (ho : w.S o = w.S 0) (A0 : 0 ≤ A) (m1 : 1 < m)
    (hr : ∀ s, w.S 0 ≤ s → w.pace s * ‖r s‖ ≤ A * s ^ (-m) * ‖x s‖) (light : ∑ j ∈ Finset.range N, w.first j + w.b₃ (w.S 0) * ‖H‖ ≤ 1 / 2)
    (oN : o < N) {t : ℝ} (ht : t ∈ Set.Icc (w.S 0) (w.S N)) :
    ‖x t - wave w g t‖ ≤ 2 * (Real.exp (∑ j ∈ Finset.range N, drag w j + loseH w ‖H‖ A m (w.S 0)) *
      (Real.sqrt (gap w h p H g x y o (w.S 0)) + ‖g (w.S 0)‖ * (∑ j ∈ Finset.range N, toll w j + errH w ‖H‖ A m (w.S 0)))) := by
  obtain ⟨n, on, hn, h'⟩ := later w.mono ho oN ht
  have t0 : 0 < t := s0_of h'.1
  refine (size_le (y := y) st hn h'.1 (light_at (norm_nonneg H) light hn h'.1)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (stays st tr so ho A0 m1 hr light n on hn t h').trans ?_
  have c := cost_le (w := w) (H := H) A0 m1 hn t0
  have T0 : 0 ≤ ∑ j ∈ Finset.range N, toll w j + errH w ‖H‖ A m (w.S 0) := add_nonneg (Finset.sum_nonneg fun j _ => toll_nonneg j) (errH_nonneg (norm_nonneg H) A0 m1 (Sky.late le_rfl))
  refine mul_le_mul (Real.exp_le_exp.mpr (used_le A0 m1 hn t0)) (add_le_add le_rfl (mul_le_mul_of_nonneg_left c (norm_nonneg _))) ?_ (Real.exp_pos _).le
  have : 0 ≤ cost w ‖H‖ A m n t := by
    refine add_nonneg (Finset.sum_nonneg fun j hj => ?_) ?_
    · have Sj : w.S j ≤ t := (w.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans h'.1
      have a : bar w j t ≤ bar w j (w.S j) := by rw [bar_entry]; exact bar_le Sj
      have k0 := w.k0
      have q0 := Sky.q0 (w := w)
      have γ := Sky.γ0 (w := w)
      have f : 0 < 3 * w.q - 2 * w.r - 1 := by have := w.fast; linarith
      have b := Real.rpow_le_rpow_of_nonpos (Sky.late (w := w) (le_refl (w.S j))) Sj (by linarith : -(3 * w.q - 2 * w.r - 1) ≤ 0)
      have e : err w j t ≤ err w j (w.S j) := by unfold err; gcongr
      linarith [first_nonneg (w := w) j]
    · have k0 := w.k0
      have q0 := Sky.q0 (w := w)
      have S0 : 0 < w.S 0 := Sky.late le_rfl
      have H0 := norm_nonneg H
      have f : 0 < 3 * w.q - 1 := by linarith
      have m0 : 0 < m - 1 := by linarith
      have b1 := Real.rpow_le_rpow_of_nonpos S0 ht.1 (by linarith : -(3 * w.q - 1) ≤ 0)
      have b2 := Real.rpow_le_rpow_of_nonpos S0 ht.1 (by linarith : -2 * w.q ≤ 0)
      have b3 := Real.rpow_le_rpow_of_nonpos S0 ht.1 (by linarith : -(m - 1) ≤ 0)
      have : errH w ‖H‖ A m t ≤ errH w ‖H‖ A m (w.S 0) := by unfold errH Sky.b₃; gcongr
      linarith
  have := mul_nonneg (norm_nonneg (g (w.S 0))) this
  have := Real.sqrt_nonneg (gap w h p H g x y o (w.S 0))
  linarith

/-- The number of the bound for infinitely many waves. -/
noncomputable def limit (w : Sky) (M A m : ℝ) : ℝ := 2 * Real.exp (∑' j, drag w j + loseH w M A m (w.S 0))
noncomputable def total (w : Sky) (M A m : ℝ) : ℝ := ∑' j, toll w j + errH w M A m (w.S 0)

theorem drag_sum (s1 : Summable w.first) : Summable (drag w) := s1.mul_left _
theorem toll_sum (s1 : Summable w.first) (s2 : Summable fun j => w.first j ^ 2 * w.S j ^ (w.q + 1)) : Summable (toll w) := (s2.mul_left _).add (s1.mul_left _)

/-- **Infinitely many waves, for ever.** Let the shares of the waves at their
    entries add up to a finite number, and also their squares times S^(q+1). Then the
    distance between a solution and the trial solution stays below one bound at all
    sizes. In our universe both sums are finite if the volumes V at which the waves
    enter have a finite sum of 1/V. -/
theorem forever (st : ∀ N, Stage h p H N) (tr : ∀ N, Rest w h p H N g) (so : ∀ N, Solves w h p H o N x y r) (ho : w.S o = w.S 0) (A0 : 0 ≤ A) (m1 : 1 < m)
    (hr : ∀ s, w.S 0 ≤ s → w.pace s * ‖r s‖ ≤ A * s ^ (-m) * ‖x s‖)
    (s1 : Summable w.first) (s2 : Summable fun j => w.first j ^ 2 * w.S j ^ (w.q + 1)) (light : ∑' j, w.first j + w.b₃ (w.S 0) * ‖H‖ ≤ 1 / 2)
    (all : Tendsto w.S atTop atTop) {t : ℝ} (ht : w.S 0 ≤ t) :
    ‖x t - wave w g t‖ ≤ limit w ‖H‖ A m * (Real.sqrt (gap w h p H g x y o (w.S 0)) + ‖g (w.S 0)‖ * total w ‖H‖ A m) := by
  obtain ⟨N, hN, oN⟩ := ((all.eventually_ge_atTop t).and (eventually_gt_atTop o)).exists
  have l : ∑ j ∈ Finset.range N, w.first j + w.b₃ (w.S 0) * ‖H‖ ≤ 1 / 2 :=
    (add_le_add (s1.sum_le_tsum _ fun j _ => first_nonneg j) le_rfl).trans light
  refine (follows (st N) (tr N) (so N) ho A0 m1 hr l oN ⟨ht, hN⟩).trans ?_
  have d := (drag_sum s1).sum_le_tsum (Finset.range N) fun j _ => drag_nonneg j
  have c := (toll_sum s1 s2).sum_le_tsum (Finset.range N) fun j _ => toll_nonneg j
  have e := errH_nonneg (w := w) (norm_nonneg H) A0 m1 (Sky.late (le_refl (w.S 0)))
  have c0 : 0 ≤ ∑ j ∈ Finset.range N, toll w j := Finset.sum_nonneg fun j _ => toll_nonneg j
  rw [limit, total, mul_assoc]
  have := norm_nonneg (g (w.S 0))
  have := Real.sqrt_nonneg (gap w h p H g x y o (w.S 0))
  gcongr

/-- Nothing is a trial solution too. -/
theorem rest_zero : Rest w h p H N (fun _ => (0 : F)) where
  bell j _ s _ := by simp [Bell]
  cont := continuousOn_const
  conth j _ := by simpa using continuousOn_const
  contp j _ := by simpa using continuousOn_const
  moves n _ s _ := by simpa using hasDerivAt_const s (0 : F)
  movesh n _ s _ j _ := by simpa using hasDerivAt_const s (0 : F)
  movesp n _ s _ j _ := by simpa using hasDerivAt_const s (0 : F)

/-- **No solution grows without limit**, whatever its waves and its matter do at the start. -/
theorem bounded (st : ∀ N, Stage h p H N) (so : ∀ N, Solves w h p H o N x y r) (ho : w.S o = w.S 0) (A0 : 0 ≤ A) (m1 : 1 < m)
    (hr : ∀ s, w.S 0 ≤ s → w.pace s * ‖r s‖ ≤ A * s ^ (-m) * ‖x s‖)
    (s1 : Summable w.first) (s2 : Summable fun j => w.first j ^ 2 * w.S j ^ (w.q + 1)) (light : ∑' j, w.first j + w.b₃ (w.S 0) * ‖H‖ ≤ 1 / 2)
    (all : Tendsto w.S atTop atTop) : ∃ B, ∀ t, w.S 0 ≤ t → ‖x t‖ ≤ B :=
  ⟨_, fun t ht => by
    have := forever st (fun N => rest_zero) so ho A0 m1 hr s1 s2 light all ht
    simpa only [wave, smul_zero, sub_zero, norm_zero, zero_mul, add_zero] using this⟩

/-- **The matter of a solution follows the one time.** Let the solution start as the
    trial solution. A quantity C that changes the energy of the matter by ν turns with exp(iντ), up to an
    error that adds up the costs of all waves. -/
theorem clock (st : ∀ N, Stage h p H N) (tr : ∀ N, Rest w h p H N g) (so : ∀ N, Solves w h p H o N x y r) (ho : w.S o = w.S 0) (A0 : 0 ≤ A) (m1 : 1 < m)
    (hr : ∀ s, w.S 0 ≤ s → w.pace s * ‖r s‖ ≤ A * s ^ (-m) * ‖x s‖)
    (s1 : Summable w.first) (s2 : Summable fun j => w.first j ^ 2 * w.S j ^ (w.q + 1)) (light : ∑' j, w.first j + w.b₃ (w.S 0) * ‖H‖ ≤ 1 / 2)
    (all : Tendsto w.S atTop atTop) {C : F →L[ℂ] F} (hC : ∀ N, Of h p N C) {ν : ℝ} (e : ∀ x, H (C x) - C (H x) = (ν : ℂ) • C x) {t : ℝ} (ht : w.S 0 ≤ t) :
    ‖inner ℂ (x t) (C (x t)) - exp (I * ν * ((time w t - time w (w.S 0) : ℝ) : ℂ)) * inner ℂ (g (w.S 0)) (C (g (w.S 0)))‖ ≤
      ‖C‖ * (2 * ‖g (w.S 0)‖ + limit w ‖H‖ A m * (Real.sqrt (gap w h p H g x y o (w.S 0)) + ‖g (w.S 0)‖ * total w ‖H‖ A m)) *
        (limit w ‖H‖ A m * (Real.sqrt (gap w h p H g x y o (w.S 0)) + ‖g (w.S 0)‖ * total w ‖H‖ A m)) := by
  have b := forever st tr so ho A0 m1 hr s1 s2 light all ht
  set δ := limit w ‖H‖ A m * (Real.sqrt (gap w h p H g x y o (w.S 0)) + ‖g (w.S 0)‖ * total w ‖H‖ A m) with hδ
  obtain ⟨N, hN⟩ := (all.eventually_ge_atTop t).exists
  have T := turns (st N) (tr N) (hC N) e t ⟨ht, hN⟩
  have G := norm_same (st N) (tr N) t ⟨ht, hN⟩
  have wg : inner ℂ (wave w g t) (C (wave w g t)) = inner ℂ (g t) (C (g t)) := by
    rw [wave, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, spin_norm]; simp
  have wn : ‖wave w g t‖ = ‖g (w.S 0)‖ := by rw [wave, norm_smul, spin_norm, one_mul, G]
  rw [← T, ← wg]
  have sp : inner ℂ (x t) (C (x t)) - inner ℂ (wave w g t) (C (wave w g t)) = inner ℂ (x t - wave w g t) (C (x t)) + inner ℂ (wave w g t) (C (x t - wave w g t)) := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  have xt : ‖x t‖ ≤ ‖g (w.S 0)‖ + δ := by
    calc ‖x t‖ = ‖wave w g t + (x t - wave w g t)‖ := by rw [add_sub_cancel]
      _ ≤ ‖wave w g t‖ + ‖x t - wave w g t‖ := norm_add_le _ _
      _ ≤ _ := by rw [wn]; linarith
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans b
  rw [sp]
  refine (norm_add_le _ _).trans ?_
  have i1 : ‖inner ℂ (x t - wave w g t) (C (x t))‖ ≤ δ * (‖C‖ * (‖g (w.S 0)‖ + δ)) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul b ((C.le_opNorm _).trans (by gcongr)) (norm_nonneg _) δ0)
  have i2 : ‖inner ℂ (wave w g t) (C (x t - wave w g t))‖ ≤ ‖g (w.S 0)‖ * (‖C‖ * δ) := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [wn]
    exact mul_le_mul_of_nonneg_left ((C.le_opNorm _).trans (by gcongr)) (norm_nonneg _)
  linarith

#print axioms follows
#print axioms forever
#print axioms bounded
#print axioms clock
end Sea
