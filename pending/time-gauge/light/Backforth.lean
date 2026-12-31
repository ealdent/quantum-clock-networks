import Truecounts

/- **An atom in light cannot keep its level.** An atom with two levels and one wave act on each other with the full interaction. In this interaction the atom may go up or down, and the wave may gain or lose a quantum, in every combination. Take a state of both with one exact energy, so that nothing ever changes in it. The amplitudes of such a state obey two equations between neighbouring numbers of quanta (`Sharp`). It is shown that the level of the atom is tied to some power of the wave, and that this tie has a least size that does not depend on the state (`must`). In the usual approximation, which leaves out half of the combinations, this is false.

The proof goes by contradiction. The amplitudes fall quickly with the distance from the mean number of quanta, with one bound for all states (`falls`). If there were states with weaker and weaker ties, a limit of them would obey the equations with one fixed strength, and in it the level would have no tie at all. Such a limit does not exist (`no_solution`): the two mixed connections would swing for ever without becoming smaller, so they are zero, the atom would be up and down with the same chance, and this contradicts the fact that it has a state of its own at each position of the wave. -/
namespace Backforth
open scoped ComplexConjugate
open Filter Topology
open Truecounts (root)

section connections
variable {X Y X' Y' : ℤ → ℂ}

/-- The connection of two sequences at the distance `m`. -/
noncomputable def cor (X Y : ℤ → ℂ) (m : ℤ) : ℂ := ∑' n, conj (X n) * Y (n + m)

theorem shifted (hY : Summable fun n => ‖Y n‖) (m : ℤ) : Summable fun n => ‖Y (n + m)‖ := (Equiv.addRight m).summable_iff.mpr hY

theorem bound (hY : Summable fun n => ‖Y n‖) (n : ℤ) : ‖Y n‖ ≤ ∑' n, ‖Y n‖ := hY.le_tsum n fun _ _ => norm_nonneg _

theorem terms (hX : Summable fun n => ‖X n‖) (hY : Summable fun n => ‖Y n‖) (i j : ℤ) : Summable fun n => conj (X (n + i)) * Y (n + j) :=
  Summable.of_norm_bounded ((shifted hX i).mul_right (∑' n, ‖Y n‖)) fun n => by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (bound hY _) (norm_nonneg _)

theorem cor_at (X Y : ℤ → ℂ) (i j : ℤ) : ∑' n, conj (X (n + i)) * Y (n + j) = cor X Y (j - i) := by
  rw [cor, ← (Equiv.addRight i).tsum_eq fun n => conj (X n) * Y (n + (j - i))]
  exact tsum_congr fun n => by simp only [Equiv.coe_addRight]; rw [show n + i + (j - i) = n + j by ring]

/-- The relation between the connections that follows from two equations with one exact energy. -/
theorem moment (hX : Summable fun n => ‖X n‖) (hY : Summable fun n => ‖Y n‖) (hX' : Summable fun n => ‖X' n‖) (hY' : Summable fun n => ‖Y' n‖) {f φ p q ρ : ℝ}
    (eX : ∀ n : ℤ, ((f * (φ - n) - p : ℝ) : ℂ) * X n = ρ * (X' (n + 1) + X' (n + -1))) (eY : ∀ n : ℤ, ((f * (φ - n) - q : ℝ) : ℂ) * Y n = ρ * (Y' (n + 1) + Y' (n + -1))) (m : ℤ) :
    ((f * m + q - p : ℝ) : ℂ) * cor X Y m = ρ * (cor X' Y (m - 1) + cor X' Y (m + 1) - cor X Y' (m + 1) - cor X Y' (m - 1)) := by
  have e : ∀ n : ℤ, ((f * m + q - p : ℝ) : ℂ) * (conj (X n) * Y (n + m)) = ρ * (conj (X' (n + 1)) * Y (n + m) + conj (X' (n + -1)) * Y (n + m) - conj (X (n + 0)) * Y' (n + (m + 1)) - conj (X (n + 0)) * Y' (n + (m - 1))) := fun n => by
    have a := congrArg conj (eX n)
    have b := eY (n + m)
    simp only [map_mul, map_add, Complex.conj_ofReal] at a
    rw [add_zero, show n + (m + 1) = n + m + 1 by ring, show n + (m - 1) = n + m + -1 by ring]
    push_cast at a b ⊢
    linear_combination Y (n + m) * a - conj (X n) * b
  rw [cor, ← tsum_mul_left, tsum_congr e, tsum_mul_left]
  congr 1
  have t1 := terms hX' hY 1 m
  have t2 := terms hX' hY (-1) m
  have t3 := terms hX hY' 0 (m + 1)
  have t4 := terms hX hY' 0 (m - 1)
  rw [((t1.add t2).sub t3).tsum_sub t4, (t1.add t2).tsum_sub t3, t1.tsum_add t2, cor_at, cor_at, cor_at, cor_at]
  simp only [sub_neg_eq_add, sub_zero]

/-- All connections together are the product of the sums. -/
theorem all_cor (hX : Summable fun n => ‖X n‖) (hY : Summable fun n => ‖Y n‖) : Summable (cor X Y) ∧ ∑' m, cor X Y m = conj (∑' n, X n) * ∑' n, Y n := by
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun x => (x.2, x.2 + x.1), fun x => (x.2 - x.1, x.1), fun x => by simp, fun x => by simp⟩
  have hX' : Summable fun n => ‖conj (X n)‖ := by simpa only [RCLike.norm_conj] using hX
  have s : Summable fun x : ℤ × ℤ => conj (X x.1) * Y x.2 := (hX'.mul_norm hY).of_norm
  have s' : Summable fun x : ℤ × ℤ => conj (X x.2) * Y (x.2 + x.1) := (e.summable_iff (f := fun x : ℤ × ℤ => conj (X x.1) * Y x.2)).mpr s
  refine ⟨s'.prod, ?_⟩
  have h := e.tsum_eq fun x : ℤ × ℤ => conj (X x.1) * Y x.2
  have p := tsum_mul_tsum_of_summable_norm hX' hY
  rw [Complex.conj_tsum, p, ← h]
  exact s'.tsum_prod.symm

theorem cor_conj (X Y : ℤ → ℂ) (m : ℤ) : conj (cor X Y m) = cor Y X (-m) := by
  have h := cor_at Y X m 0
  rw [zero_sub] at h
  rw [cor, Complex.conj_tsum, ← h]
  exact tsum_congr fun n => by rw [map_mul, Complex.conj_conj, mul_comm, add_zero]

/-- A sequence that only changes its sign from every second place to the next, and that can be added up, is zero. -/
theorem no_swing {w : ℤ → ℂ} (h : ∀ m, w (m - 1) + w (m + 1) = 0) (s : Summable w) (m : ℤ) : w m = 0 := by
  have step : ∀ k : ℕ, ‖w (m + 2 * k)‖ = ‖w m‖ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have e := h (m + 2 * k + 1)
      rw [show m + 2 * (k : ℤ) + 1 - 1 = m + 2 * k by ring, show m + 2 * (k : ℤ) + 1 + 1 = m + 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring] at e
      rw [← ih, ← norm_neg (w (m + 2 * (k : ℤ))), eq_neg_of_add_eq_zero_right e]
  have inj : Function.Injective fun k : ℕ => m + 2 * (k : ℤ) := fun a b h => by simpa using h
  have t : Tendsto (fun k : ℕ => ‖w (m + 2 * (k : ℤ))‖) atTop (𝓝 0) := by
    simpa using ((s.comp_injective inj).tendsto_atTop_zero).norm
  simp only [step] at t
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds t)

/-- **The atom cannot keep its level.** Let `u` and `d` obey the exact equations of an atom in a strong wave. If the level of the atom has no connection with any power of the wave, both sequences are zero. -/
theorem no_solution {u d : ℤ → ℂ} (hu : Summable fun n => ‖u n‖) (hd : Summable fun n => ‖d n‖) {f φ ω ρ : ℝ} (f0 : f ≠ 0) (w0 : ω ≠ 0) (r0 : ρ ≠ 0)
    (eu : ∀ n : ℤ, ((f * (φ - n) - ω : ℝ) : ℂ) * u n = ρ * (d (n + 1) + d (n + -1))) (ed : ∀ n : ℤ, ((f * (φ - n) - 0 : ℝ) : ℂ) * d n = ρ * (u (n + 1) + u (n + -1)))
    (still : ∀ m, m ≠ 0 → cor u u m = 0) : cor u u 0 + cor d d 0 = 0 := by
  have F : (f : ℂ) ≠ 0 := by exact_mod_cast f0
  have O : (ω : ℂ) ≠ 0 := by exact_mod_cast w0
  have P : (ρ : ℂ) ≠ 0 := by exact_mod_cast r0
  have q := moment hu hu hd hd eu eu
  have s := moment hd hd hu hu ed ed
  have v := moment hu hd hd hu eu ed
  have v' := moment hd hu hu hd ed eu
  push_cast at q s v v'
  -- the level "down" has no connection either
  have still' : ∀ m, m ≠ 0 → cor d d m = 0 := fun m m0 => by
    have M : (m : ℂ) ≠ 0 := by exact_mod_cast m0
    have h : (f : ℂ) * m * cor d d m = 0 := by linear_combination q m + s m - (f : ℂ) * m * still m m0
    simpa [F, M] using h
  -- the two mixed connections are equal
  have w : ∀ m, cor d u m = cor u d m := fun m => by
    refine sub_eq_zero.mp (no_swing (w := fun m => cor d u m - cor u d m) (fun m => ?_) ((all_cor hd hu).1.sub (all_cor hu hd).1) m)
    have h : (ρ : ℂ) * ((cor d u (m - 1) - cor u d (m - 1)) + (cor d u (m + 1) - cor u d (m + 1))) = 0 := by
      rcases eq_or_ne m 0 with rfl | m0
      · linear_combination (norm := (push_cast; ring_nf)) -q 0
      · linear_combination -q m + (f : ℂ) * m * still m m0
    simpa [P] using h
  -- and they are zero
  have z : ∀ m, cor u d m = 0 := fun m => by
    rcases eq_or_ne m 0 with rfl | m0
    · have a := v 0
      rw [still _ (by norm_num), still _ (by norm_num), still' _ (by norm_num), still' _ (by norm_num)] at a
      have h : (ω : ℂ) * cor u d 0 = 0 := by linear_combination (norm := (push_cast; ring_nf)) -a
      simpa [O] using h
    · have M : (m : ℂ) ≠ 0 := by exact_mod_cast m0
      have a := v m
      have b := v' m
      rw [w] at b
      have h : (f : ℂ) * m * cor u d m = 0 := by linear_combination (a + b) / 2
      simpa [F, M] using h
  have even : cor u u 0 = cor d d 0 := by
    have a := v 1
    rw [z, show (1 : ℤ) - 1 = 0 by ring, still (1 + 1) (by norm_num), still' (1 + 1) (by norm_num)] at a
    have h : (ρ : ℂ) * (cor u u 0 - cor d d 0) = 0 := by linear_combination a
    exact sub_eq_zero.mp (by simpa [P] using h)
  have su := (all_cor hu hu).2
  have sd := (all_cor hd hd).2
  have sv := (all_cor hu hd).2
  rw [tsum_eq_single 0 still] at su
  rw [tsum_eq_single 0 still'] at sd
  simp only [z, tsum_zero] at sv
  have sv' := congrArg conj sv
  rw [map_zero, map_mul, Complex.conj_conj] at sv'
  have h : cor u u 0 * cor d d 0 = 0 := by rw [su, sd]; linear_combination -(conj (∑' n, d n) * ∑' n, u n) * sv
  rw [even] at h ⊢
  rw [mul_self_eq_zero.mp h, add_zero]

end connections

/-- Sums of sequences with one common bound go to the sum of the limit. -/
theorem sums_go {J : Type*} {F : Filter J} {x : J → ℤ → ℂ} {y : ℤ → ℂ} {b : ℤ → ℝ} (hb : Summable b) (less : ∀ j n, ‖x j n‖ ≤ b n) (less' : ∀ n, ‖y n‖ ≤ b n) (go : ∀ n, Tendsto (fun j => x j n) F (𝓝 (y n))) : Tendsto (fun j => ∑' n, x j n) F (𝓝 (∑' n, y n)) := by
  have sy : Summable y := hb.of_norm_bounded less'
  have sx : ∀ j, Summable (x j) := fun j => hb.of_norm_bounded (less j)
  rw [Metric.tendsto_nhds]
  intro ε e0
  obtain ⟨s, hs⟩ := (tendsto_order.mp hb.hasSum).1 _ (sub_lt_self (∑' n, b n) (by positivity : 0 < ε / 4)) |>.exists_forall_of_atTop.imp fun s h => h s le_rfl
  have out : ∀ z : ℤ → ℂ, Summable z → (∀ n, ‖z n‖ ≤ b n) → ‖∑' n, z n - ∑ n ∈ s, z n‖ ≤ ε / 4 := fun z sz hz => by
    rw [← sz.sum_add_tsum_subtype_compl s, add_sub_cancel_left]
    have t : ‖∑' n : {n // n ∉ s}, z n‖ ≤ ∑' n : {n // n ∉ s}, b n := tsum_of_norm_bounded (hb.subtype _).hasSum fun n => hz n
    refine t.trans ?_
    have := hb.sum_add_tsum_subtype_compl s
    linarith
  have fin : ∀ᶠ j in F, ‖∑ n ∈ s, x j n - ∑ n ∈ s, y n‖ < ε / 4 := by
    have h : Tendsto (fun j => ∑ n ∈ s, x j n) F (𝓝 (∑ n ∈ s, y n)) := tendsto_finset_sum _ fun n _ => go n
    simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp h) (ε / 4) (by positivity)
  filter_upwards [fin] with j hj
  rw [dist_eq_norm, show ∑' n, x j n - ∑' n, y n = (∑' n, x j n - ∑ n ∈ s, x j n) + (∑ n ∈ s, x j n - ∑ n ∈ s, y n) - (∑' n, y n - ∑ n ∈ s, y n) by ring]
  have a := out _ (sx j) (less j)
  have b' := out _ sy less'
  have c := norm_sub_le ((∑' n, x j n - ∑ n ∈ s, x j n) + (∑ n ∈ s, x j n - ∑ n ∈ s, y n)) (∑' n, y n - ∑ n ∈ s, y n)
  have d := norm_add_le (∑' n, x j n - ∑ n ∈ s, x j n) (∑ n ∈ s, x j n - ∑ n ∈ s, y n)
  linarith

/-- The common bound. -/
noncomputable def fall (n : ℤ) : ℝ := ((1 + |(n : ℝ)|) ^ 2)⁻¹

theorem fall_sum : Summable fall := by
  have nat : Summable fun n : ℕ => (((1 : ℝ) + n) ^ 2)⁻¹ := by
    refine summable_of_sum_range_le (c := 2) (fun n => by positivity) fun N => ?_
    have h : ∑ i ∈ Finset.range N, (((1 : ℝ) + i) ^ 2)⁻¹ ≤ 2 - 2 / (1 + N) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have p : (0 : ℝ) < 1 + N := by positivity
        have k : (((1 : ℝ) + N) ^ 2)⁻¹ ≤ 2 / (1 + N) - 2 / (1 + (N + 1 : ℕ)) := by
          push_cast
          rw [div_sub_div _ _ p.ne' (by positivity), inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) N]
        linarith
    have : (0 : ℝ) ≤ 2 / (1 + N) := by positivity
    linarith
  refine Summable.of_nat_of_neg ?_ ?_
  · exact nat.congr fun n => by simp [fall]
  · exact nat.congr fun n => by simp [fall]

/-- One step of the bound: if a number is tied to its neighbours with a strength that falls with the distance, it falls one power faster than they do. -/
theorem faster {P : ℤ → ℝ} {K C : ℝ} (K0 : 0 ≤ K) (tied : ∀ n : ℤ, (1 + |(n : ℝ)|) * P n ≤ K * (P (n - 1) + P n + P (n + 1))) (j : ℕ) (C0 : 0 ≤ C) (h : ∀ n : ℤ, P n * (1 + |(n : ℝ)|) ^ j ≤ C) (n : ℤ) : P n * (1 + |(n : ℝ)|) ^ (j + 1) ≤ K * (3 * (2 ^ j * C)) := by
  have near : ∀ i : ℤ, |(i : ℝ)| ≤ 1 → P (n + i) * (1 + |(n : ℝ)|) ^ j ≤ 2 ^ j * C := fun i hi => by
    have a : 1 + |(n : ℝ)| ≤ 2 * (1 + |((n + i : ℤ) : ℝ)|) := by
      have : |(n : ℝ)| ≤ |((n + i : ℤ) : ℝ)| + |(i : ℝ)| := by
        have := abs_sub ((n + i : ℤ) : ℝ) (i : ℝ)
        push_cast at this ⊢
        simpa using this
      have := abs_nonneg ((n + i : ℤ) : ℝ)
      linarith
    rcases le_or_gt 0 (P (n + i)) with p | p
    · calc P (n + i) * (1 + |(n : ℝ)|) ^ j ≤ P (n + i) * (2 * (1 + |((n + i : ℤ) : ℝ)|)) ^ j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a j) p
        _ = 2 ^ j * (P (n + i) * (1 + |((n + i : ℤ) : ℝ)|) ^ j) := by rw [mul_pow]; ring
        _ ≤ 2 ^ j * C := mul_le_mul_of_nonneg_left (h _) (by positivity)
    · exact (mul_nonpos_of_nonpos_of_nonneg p.le (by positivity)).trans (by positivity)
  have a := near (-1) (by simp)
  have b := near 0 (by simp)
  have c := near 1 (by simp)
  rw [add_zero] at b
  have q : (0 : ℝ) ≤ (1 + |(n : ℝ)|) ^ j := by positivity
  calc P n * (1 + |(n : ℝ)|) ^ (j + 1) = (1 + |(n : ℝ)|) * P n * (1 + |(n : ℝ)|) ^ j := by ring
    _ ≤ K * (P (n - 1) + P n + P (n + 1)) * (1 + |(n : ℝ)|) ^ j := mul_le_mul_of_nonneg_right (tied n) q
    _ = K * (P (n + -1) * (1 + |(n : ℝ)|) ^ j + P n * (1 + |(n : ℝ)|) ^ j + P (n + 1) * (1 + |(n : ℝ)|) ^ j) := by rw [show n + -1 = n - 1 by ring]; ring
    _ ≤ K * (3 * (2 ^ j * C)) := mul_le_mul_of_nonneg_left (by linarith) K0

/-- The bound for two sequences that obey the equations of atom and wave, with any strengths up to `A`. -/
theorem falls {x y : ℤ → ℂ} {R : ℤ → ℝ} {f φ ω A : ℝ} (f0 : 0 < f) (φ0 : 0 ≤ φ) (φ1 : φ ≤ 1) (hR : ∀ n, |R n| ≤ A) (hx : ∀ n, ‖x n‖ ≤ 1) (hy : ∀ n, ‖y n‖ ≤ 1)
    (ex : ∀ n : ℤ, ((f * (φ - n) - ω : ℝ) : ℂ) * x n = R (n + 1) * y (n + 1) + R n * y (n - 1)) (ey : ∀ n : ℤ, ((f * (φ - n) : ℝ) : ℂ) * y n = R (n + 1) * x (n + 1) + R n * x (n - 1)) :
    ∀ n, ‖x n‖ + ‖y n‖ ≤ (2 + (|ω| + A) / f) * (3 * (2 * ((2 + (|ω| + A) / f) * (3 * 2)))) * fall n := by
  have A0 : 0 ≤ A := (abs_nonneg _).trans (hR 0)
  set K := 2 + (|ω| + A) / f with hK
  have K0 : 0 ≤ K := by positivity
  have one : ∀ {z z' w w' : ℂ} {s s' : ℝ} {c g : ℝ}, |s| ≤ A → |s'| ≤ A → ((c - g : ℝ) : ℂ) * z = s * w + s' * w' → |c| * ‖z‖ ≤ |g| * ‖z‖ + A * (‖w‖ + ‖w'‖) := fun {z z' w w' s s' c g} hs hs' h => by
    have e : ((c : ℝ) : ℂ) * z = (g : ℂ) * z + (s * w + s' * w') := by rw [← h]; push_cast; ring
    have n := congrArg norm e
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at n
    rw [n]
    refine (norm_add_le _ _).trans (add_le_add (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]) ((norm_add_le _ _).trans ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) (mul_le_mul_of_nonneg_right hs' (norm_nonneg _))
  have tied : ∀ n : ℤ, (1 + |(n : ℝ)|) * (‖x n‖ + ‖y n‖) ≤ K * ((‖x (n - 1)‖ + ‖y (n - 1)‖) + (‖x n‖ + ‖y n‖) + (‖x (n + 1)‖ + ‖y (n + 1)‖)) := fun n => by
    have a := one (z' := 0) (hR (n + 1)) (hR n) (ex n)
    have b := one (z' := 0) (g := 0) (hR (n + 1)) (hR n) (by rw [sub_zero]; exact ey n)
    rw [abs_zero, zero_mul, zero_add] at b
    have c : |(n : ℝ)| ≤ |φ - n| + 1 := by
      have := abs_sub_abs_le_abs_sub (n : ℝ) φ
      rw [abs_sub_comm, abs_of_nonneg φ0] at this
      linarith
    rw [abs_mul, abs_of_pos f0] at a b
    set P := ‖x n‖ + ‖y n‖
    set Q := (‖x (n - 1)‖ + ‖y (n - 1)‖) + (‖x (n + 1)‖ + ‖y (n + 1)‖)
    have P0 : 0 ≤ P := by positivity
    have Q0 : 0 ≤ Q := by positivity
    have s : f * (|φ - n| * P) ≤ |ω| * P + A * Q := by
      have : 0 ≤ |ω| * ‖y n‖ := by positivity
      simp only [P, Q]
      nlinarith
    have s' : |φ - n| * P ≤ (|ω| + A) / f * (P + Q) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ f0]
      have := mul_nonneg (abs_nonneg ω) Q0
      have := mul_nonneg A0 P0
      nlinarith
    have t : (1 + |(n : ℝ)|) * P ≤ (2 + |φ - n|) * P := mul_le_mul_of_nonneg_right (by linarith) P0
    calc (1 + |(n : ℝ)|) * P ≤ 2 * P + |φ - n| * P := by linarith
      _ ≤ 2 * (P + Q) + (|ω| + A) / f * (P + Q) := by linarith
      _ = K * ((‖x (n - 1)‖ + ‖y (n - 1)‖) + P + (‖x (n + 1)‖ + ‖y (n + 1)‖)) := by rw [hK]; simp only [Q]; ring
  have h0 := faster (P := fun n => ‖x n‖ + ‖y n‖) K0 tied 0 zero_le_two fun n => by simpa using (by linarith [hx n, hy n] : ‖x n‖ + ‖y n‖ ≤ 2)
  have h1 := faster (P := fun n => ‖x n‖ + ‖y n‖) K0 tied 1 (by positivity) h0
  intro n
  have h := h1 n
  rw [fall, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa using h

/-- An atom and one wave in a state with one exact energy, written in numbers of quanta. `u n` belongs to "atom up, `n` quanta", `d n` to "atom down, `n` quanta". The atom has the frequency `ω`, the wave has the frequency `f`, and `a` is the strength of the full interaction at `N` quanta. -/
structure Sharp (f ω a E : ℝ) (N : ℕ) (u d : ℕ → ℂ) : Prop where
  su : Summable fun n => ‖u n‖ ^ 2
  sd : Summable fun n => ‖d n‖ ^ 2
  one : ∑' n, ‖u n‖ ^ 2 + ∑' n, ‖d n‖ ^ 2 = 1
  up : ∀ n : ℕ, ((E - f * n - ω : ℝ) : ℂ) * u n = ((a * root N (n + 1) : ℝ) : ℂ) * d (n + 1) + ((a * root N n : ℝ) : ℂ) * d (n - 1)
  down : ∀ n : ℕ, ((E - f * n : ℝ) : ℂ) * d n = ((a * root N (n + 1) : ℝ) : ℂ) * u (n + 1) + ((a * root N n : ℝ) : ℂ) * u (n - 1)

variable {f ω a E : ℝ} {N : ℕ} {u d : ℕ → ℂ}

/-- The sequence with zeros below the empty wave, counted from the number `k`. -/
noncomputable def seen (u : ℕ → ℂ) (k n : ℤ) : ℂ := if 0 ≤ n + k then u (n + k).toNat else 0

/-- The strength of the exchange, counted from the number `k`. -/
noncomputable def pull (a : ℝ) (N : ℕ) (k n : ℤ) : ℝ := a * root N (n + k).toNat

theorem root_zero (N : ℕ) : root N 0 = 0 := by simp [root]

theorem seen_nat (u : ℕ → ℂ) {k n : ℤ} {m : ℕ} (h : n + k = m) : seen u k n = u m := by rw [seen, h, if_pos (Int.natCast_nonneg m), Int.toNat_natCast]

theorem pull_nat (a : ℝ) (N : ℕ) {k n : ℤ} {m : ℕ} (h : n + k = m) : pull a N k n = a * root N m := by rw [pull, h, Int.toNat_natCast]

theorem pull_none (a : ℝ) (N : ℕ) {k n : ℤ} (h : n + k ≤ 0) : pull a N k n = 0 := by rw [pull, Int.toNat_of_nonpos h, root_zero, mul_zero]

theorem pull_le (a : ℝ) (N : ℕ) (k n : ℤ) : |pull a N k n| ≤ |a| := by
  rw [pull, abs_mul, abs_of_nonneg (Truecounts.root_nonneg _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Truecounts.root_le_one _ _)

/-- The equations, counted from the number `k`. -/
theorem seen_eq {p : ℝ} (h : ∀ n : ℕ, ((E - f * n - p : ℝ) : ℂ) * u n = ((a * root N (n + 1) : ℝ) : ℂ) * d (n + 1) + ((a * root N n : ℝ) : ℂ) * d (n - 1)) {φ : ℝ} {k : ℤ} (hE : E = f * (k + φ)) (n : ℤ) :
    ((f * (φ - n) - p : ℝ) : ℂ) * seen u k n = pull a N k (n + 1) * seen d k (n + 1) + pull a N k n * seen d k (n - 1) := by
  rcases le_or_gt 0 (n + k) with p0 | p0
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le p0
    have e : (n : ℝ) + k = m := by exact_mod_cast hm
    have c : f * (φ - n) - p = E - f * m - p := by rw [hE, ← e]; ring
    rw [c, seen_nat u hm, h m, pull_nat a N hm, pull_nat a N (m := m + 1) (by push_cast; linarith), seen_nat d (m := m + 1) (by push_cast; linarith)]
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · simp [root_zero]
    · rw [seen_nat d (n := n - 1) (m := m - 1) (by push_cast [Nat.cast_sub (Nat.succ_le_of_lt m0)]; linarith)]
  · rw [pull_none a N (by linarith), pull_none a N p0.le, seen, if_neg (not_le.mpr p0)]
    simp

theorem seen_le {b : ℝ} (b0 : 0 ≤ b) (h : ∀ n, ‖u n‖ ≤ b) (k n : ℤ) : ‖seen u k n‖ ≤ b := by
  rw [seen]
  split
  · exact h _
  · simpa using b0

theorem Sharp.small (h : Sharp f ω a E N u d) (n : ℕ) : ‖u n‖ ≤ 1 ∧ ‖d n‖ ≤ 1 := by
  have a := h.su.le_tsum n fun _ _ => by positivity
  have b := h.sd.le_tsum n fun _ _ => by positivity
  have a' : 0 ≤ ∑' n, ‖u n‖ ^ 2 := tsum_nonneg fun _ => by positivity
  have b' : 0 ≤ ∑' n, ‖d n‖ ^ 2 := tsum_nonneg fun _ => by positivity
  have o := h.one
  exact ⟨by nlinarith [norm_nonneg (u n)], by nlinarith [norm_nonneg (d n)]⟩

/-- A sum over all whole numbers of something that is zero below the empty wave. -/
theorem from_zero (g : ℤ → ℂ) (k : ℤ) (h : ∀ n, n + k < 0 → g n = 0) : ∑' n, g n = ∑' m : ℕ, g (m - k) := by
  rw [← (Equiv.subRight k).tsum_eq g]
  have inj : Function.Injective fun m : ℕ => (m : ℤ) := Nat.cast_injective
  refine (inj.tsum_eq (f := fun n : ℤ => g (Equiv.subRight k n)) fun n hn => ?_).symm
  by_contra c
  refine hn (h _ ?_)
  rw [Equiv.subRight_apply, sub_add_cancel]
  by_contra q
  exact c ⟨n.toNat, Int.toNat_of_nonneg (not_lt.mp q)⟩

theorem seen_cor (u : ℕ → ℂ) (k : ℤ) (m : ℕ) : cor (seen u k) (seen u k) m = ∑' n, conj (u n) * u (n + m) := by
  rw [cor, from_zero _ k fun n hn => by rw [seen, if_neg (not_le.mpr hn), map_zero, zero_mul]]
  exact tsum_congr fun n => by rw [seen_nat u (m := n) (by ring), seen_nat u (m := n + m) (by push_cast; ring)]

theorem Sharp.whole (h : Sharp f ω a E N u d) (k : ℤ) : cor (seen u k) (seen u k) 0 + cor (seen d k) (seen d k) 0 = 1 := by
  have e : ∀ v : ℕ → ℂ, cor (seen v k) (seen v k) 0 = ((∑' n, ‖v n‖ ^ 2 : ℝ) : ℂ) := fun v => by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, seen_cor, Complex.ofReal_tsum]
    exact tsum_congr fun n => by rw [add_zero, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e, e, ← Complex.ofReal_add, h.one, Complex.ofReal_one]

/-- The strength hardly changes from one number of quanta to another, if the unit `N` is large. -/
theorem root_near (N m m' : ℕ) : |root N m - root N m'| ≤ √(|(m : ℝ) - m'| / N) := by
  have key : ∀ x y : ℝ, 0 ≤ y → √x - √y ≤ √|x - y| := fun x y y0 => by
    have : √x ≤ √(y + |x - y|) := Real.sqrt_le_sqrt (by linarith [le_abs_self (x - y)])
    have := this.trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.sq_sqrt y0, Real.sq_sqrt (abs_nonneg (x - y)), Real.sqrt_nonneg y, Real.sqrt_nonneg |x - y|]⟩ : √(y + |x - y|) ≤ √y + √|x - y|)
    linarith
  have sm : |((min m N : ℕ) : ℝ) / N - ((min m' N : ℕ) : ℝ) / N| ≤ |(m : ℝ) - m'| / N := by
    rw [← sub_div, abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    push_cast
    exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
  have a := key (((min m N : ℕ) : ℝ) / N) (((min m' N : ℕ) : ℝ) / N) (by positivity)
  have b := key (((min m' N : ℕ) : ℝ) / N) (((min m N : ℕ) : ℝ) / N) (by positivity)
  rw [abs_sub_comm] at b
  have c := Real.sqrt_le_sqrt sm
  rw [root, root, abs_le]
  constructor <;> linarith

/-- A bounded sequence has a limit along a filter that decides everything. -/
theorem goes_to {V : Type*} [NormedAddCommGroup V] [ProperSpace V] {g : ℕ → V} {b : ℝ} (h : ∀ j, ‖g j‖ ≤ b) : ∃ z, ‖z‖ ≤ b ∧ Tendsto g (hyperfilter ℕ) (𝓝 z) := by
  obtain ⟨z, hz, l⟩ := (isCompact_closedBall (0 : V) b).ultrafilter_le_nhds ((hyperfilter ℕ).map g) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact Filter.univ_mem' fun j => by simpa using h j)
  exact ⟨z, by simpa using hz, l⟩

/-- The strengths near the mean number of quanta become equal. -/
theorem pull_near (a : ℝ) (N : ℕ) {k : ℤ} (k0 : 0 ≤ k) (n : ℤ) : |pull a N k n - pull a N k 0| ≤ |a| * √(|(n : ℝ)| / N) := by
  rw [pull, pull, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ((root_near _ _ _).trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)))) (abs_nonneg _)
  have h : |((n + k).toNat : ℤ) - ((0 + k).toNat : ℤ)| ≤ |n| := by
    rw [zero_add, Int.toNat_of_nonneg k0, Int.toNat_eq_max]
    rcases abs_cases n with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases max_cases (n + k) 0 with ⟨m, _⟩ | ⟨m, _⟩ <;> rw [e, m, abs_le] <;> constructor <;> linarith
  exact_mod_cast h

/-- The strength at the mean number of quanta does not become small. -/
theorem pull_ge (a : ℝ) {N : ℕ} {σ e : ℝ} (s0 : 0 < σ) (s1 : σ ≤ 1) (N0 : 2 / σ ≤ N) (he : σ * N ≤ e) : |a| * √(σ / 2) ≤ |pull a N ⌊e⌋ 0| := by
  have Np : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) N0
  have e0 : 0 ≤ e := le_trans (by positivity) he
  have big : 2 ≤ σ * N := by rw [div_le_iff₀ s0] at N0; linarith
  rw [pull, abs_mul, abs_of_nonneg (Truecounts.root_nonneg _ _), root, zero_add]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (abs_nonneg _)
  rw [le_div_iff₀ Np]
  push_cast
  have k : ((⌊e⌋.toNat : ℕ) : ℝ) = ⌊e⌋ := by exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr e0)
  rw [k]
  exact le_min (by linarith [Int.lt_floor_add_one e]) (by nlinarith)

/-- The bound of a state, counted from its mean number of quanta. The number does not depend on the state. -/
theorem Sharp.falls (h : Sharp f ω a E N u d) (f0 : 0 < f) (n : ℤ) :
    ‖seen u ⌊E / f⌋ n‖ + ‖seen d ⌊E / f⌋ n‖ ≤ (2 + (|ω| + |a|) / f) * (3 * (2 * ((2 + (|ω| + |a|) / f) * (3 * 2)))) * fall n := by
  have hE : E = f * (⌊E / f⌋ + Int.fract (E / f)) := by rw [Int.floor_add_fract]; field_simp
  exact _root_.Backforth.falls f0 (Int.fract_nonneg _) (Int.fract_lt_one _).le (pull_le a N _) (seen_le zero_le_one (fun n => (h.small n).1) _) (seen_le zero_le_one (fun n => (h.small n).2) _)
    (seen_eq h.up hE) (fun n => by simpa only [sub_zero] using seen_eq (p := 0) (by simpa only [sub_zero] using h.down) hE n) n

theorem fall_le (n : ℤ) : fall n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg (n : ℝ)]))

theorem fall_nonneg (n : ℤ) : 0 ≤ fall n := by unfold fall; positivity

/-- The connections of a limit are the limits of the connections. -/
theorem cor_goes {x : ℕ → ℤ → ℂ} {z : ℤ → ℂ} {C : ℝ} (C0 : 0 ≤ C) (hx : ∀ j n, ‖x j n‖ ≤ C * fall n) (hz : ∀ n, ‖z n‖ ≤ C * fall n) (go : ∀ n, Tendsto (fun j => x j n) (hyperfilter ℕ) (𝓝 (z n))) (m : ℤ) :
    Tendsto (fun j => cor (x j) (x j) m) (hyperfilter ℕ) (𝓝 (cor z z m)) := by
  have small : ∀ {w : ℤ → ℂ}, (∀ n, ‖w n‖ ≤ C * fall n) → ∀ n, ‖conj (w n) * w (n + m)‖ ≤ C * fall n * C := fun {w} hw n => by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hw n) ((hw _).trans (mul_le_of_le_one_right C0 (fall_le _))) (norm_nonneg _) (mul_nonneg C0 (fall_nonneg _))
  exact sums_go ((fall_sum.mul_left C).mul_right C) (fun j => small (hx j)) (small hz) fun n => ((Complex.continuous_conj.tendsto _).comp (go n)).mul (go (n + m))

/-- **The atom has to go up and down.** An atom with the frequency `ω` and a wave act on each other with the full interaction, and the state has one exact energy. Then the level of the atom is tied to a power of the wave. The numbers `c₀` and `M₀` depend only on the two frequencies, on the strength `a`, and on the share `σ` of quanta, and not on the state. No frequency has to fit. -/
theorem must {f ω a σ : ℝ} (f0 : 0 < f) (w0 : ω ≠ 0) (a0 : a ≠ 0) (s0 : 0 < σ) (s1 : σ ≤ 1) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (E : ℝ) (u d : ℕ → ℂ), Sharp f ω a E N u d → f * (σ * N) ≤ E →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ M₀ ∧ c₀ ≤ ‖∑' n, conj (u n) * u (n + m)‖ := by
  by_contra no
  push_neg at no
  -- otherwise there is a sequence of states in which the ties become weaker and weaker
  have pick : ∀ j : ℕ, ∃ N : ℕ, j + ⌈2 / σ⌉₊ ≤ N ∧ ∃ (E : ℝ) (u d : ℕ → ℂ), Sharp f ω a E N u d ∧ f * (σ * N) ≤ E ∧ ∀ m : ℕ, 1 ≤ m → m ≤ j → ‖∑' n, conj (u n) * u (n + m)‖ < 1 / ((j : ℝ) + 1) := fun j => no _ (by positivity) j _
  choose N hN E u d sharp much weak using pick
  set C := (2 + (|ω| + |a|) / f) * (3 * (2 * ((2 + (|ω| + |a|) / f) * (3 * 2)))) with hC
  have C0 : 0 ≤ C := by positivity
  let k : ℕ → ℤ := fun j => ⌊E j / f⌋
  have share : ∀ j, σ * N j ≤ E j / f := fun j => by rw [le_div_iff₀ f0]; linarith [much j]
  have k0 : ∀ j, 0 ≤ k j := fun j => Int.floor_nonneg.mpr (le_trans (by positivity) (share j))
  have bx : ∀ j n, ‖seen (u j) (k j) n‖ ≤ C * fall n := fun j n => le_trans (le_add_of_nonneg_right (norm_nonneg _)) ((sharp j).falls f0 n)
  have by_ : ∀ j n, ‖seen (d j) (k j) n‖ ≤ C * fall n := fun j n => le_trans (le_add_of_nonneg_left (norm_nonneg _)) ((sharp j).falls f0 n)
  choose x lx gx using fun n => goes_to fun j => bx j n
  choose y ly gy using fun n => goes_to fun j => by_ j n
  obtain ⟨φ, -, gφ⟩ := goes_to (g := fun j => Int.fract (E j / f)) (b := 1) fun j => by rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
  obtain ⟨ρ, -, gρ⟩ := goes_to (g := fun j => pull a (N j) (k j) 0) (b := |a|) fun j => pull_le _ _ _ _
  -- the strengths have one limit, and it is not zero
  have r0 : ρ ≠ 0 := fun h => by
    have l : |a| * √(σ / 2) ≤ |ρ| := ge_of_tendsto' ((continuous_abs.tendsto _).comp gρ) fun j => pull_ge a s0 s1 (le_trans (Nat.le_ceil _) (by exact_mod_cast (Nat.le_add_left _ _).trans (hN j))) (share j)
    rw [h, abs_zero] at l
    have : 0 < |a| * √(σ / 2) := by positivity
    linarith
  have grow : Tendsto (fun j => (N j : ℝ)) (hyperfilter ℕ) atTop := (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j => (Nat.le_add_right j _).trans (hN j)) tendsto_id)).mono_left Nat.hyperfilter_le_atTop
  have same : ∀ n, Tendsto (fun j => pull a (N j) (k j) n) (hyperfilter ℕ) (𝓝 ρ) := fun n => by
    have z : Tendsto (fun j => |a| * √(|(n : ℝ)| / N j)) (hyperfilter ℕ) (𝓝 0) := by
      have h := ((Real.continuous_sqrt.tendsto 0).comp (grow.const_div_atTop |(n : ℝ)|)).const_mul |a|
      simpa using h
    have h := (squeeze_zero_norm (fun j => pull_near a (N j) (k0 j) n) z).add gρ
    simpa using h
  have equation : ∀ {p : ℝ} {v w : ℕ → ℕ → ℂ} {v' w' : ℤ → ℂ}, (∀ n, Tendsto (fun j => seen (v j) (k j) n) (hyperfilter ℕ) (𝓝 (v' n))) → (∀ n, Tendsto (fun j => seen (w j) (k j) n) (hyperfilter ℕ) (𝓝 (w' n))) →
      (∀ j, ∀ n : ℕ, ((E j - f * n - p : ℝ) : ℂ) * v j n = ((a * root (N j) (n + 1) : ℝ) : ℂ) * w j (n + 1) + ((a * root (N j) n : ℝ) : ℂ) * w j (n - 1)) → ∀ n : ℤ, ((f * (φ - n) - p : ℝ) : ℂ) * v' n = ρ * (w' (n + 1) + w' (n + -1)) := fun {p v w v' w'} gv gw h n => by
    have hE : ∀ j, E j = f * (k j + Int.fract (E j / f)) := fun j => by rw [Int.floor_add_fract]; field_simp
    have l : Tendsto (fun j => ((f * (Int.fract (E j / f) - n) - p : ℝ) : ℂ) * seen (v j) (k j) n) (hyperfilter ℕ) (𝓝 (((f * (φ - n) - p : ℝ) : ℂ) * v' n)) :=
      ((Complex.continuous_ofReal.tendsto _).comp (((gφ.sub_const (n : ℝ)).const_mul f).sub_const p)).mul (gv n)
    have r : Tendsto (fun j => (pull a (N j) (k j) (n + 1) : ℂ) * seen (w j) (k j) (n + 1) + pull a (N j) (k j) n * seen (w j) (k j) (n - 1)) (hyperfilter ℕ) (𝓝 (ρ * w' (n + 1) + ρ * w' (n - 1))) :=
      (((Complex.continuous_ofReal.tendsto _).comp (same _)).mul (gw _)).add (((Complex.continuous_ofReal.tendsto _).comp (same _)).mul (gw _))
    rw [mul_add, show n + -1 = n - 1 by ring]
    exact tendsto_nhds_unique l (r.congr fun j => (seen_eq (h j) (hE j) n).symm)
  have cx := fun m => cor_goes C0 bx lx gx m
  have cy := fun m => cor_goes C0 by_ ly gy m
  have still : ∀ m : ℕ, 1 ≤ m → cor x x m = 0 := fun m m1 => by
    have z : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
    refine tendsto_nhds_unique (cx m) (squeeze_zero_norm' ?_ z)
    refine Nat.hyperfilter_le_atTop ?_
    filter_upwards [eventually_ge_atTop m] with j hj
    rw [seen_cor]
    exact (weak j m m1 hj).le
  have still' : ∀ m : ℤ, m ≠ 0 → cor x x m = 0 := fun m m0 => by
    rcases lt_or_gt_of_ne m0 with h | h
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h.le)
      have e := cor_conj x x n
      rw [still n (by omega), map_zero, ← hn, neg_neg] at e
      exact e.symm
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
      exact still n (by omega)
  have none := no_solution ((fall_sum.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) lx) ((fall_sum.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) ly) f0.ne' w0 r0 (equation gx gy fun j => (sharp j).up)
    (equation gy gx fun j => by simpa only [sub_zero] using (sharp j).down) still'
  have all : cor x x 0 + cor y y 0 = 1 := tendsto_nhds_unique ((cx 0).add (cy 0)) (by simpa only [(sharp _).whole] using tendsto_const_nhds)
  exact zero_ne_one (none.symm.trans all)

#print axioms shifted
#print axioms bound
#print axioms terms
#print axioms cor_at
#print axioms moment
#print axioms all_cor
#print axioms cor_conj
#print axioms no_swing
#print axioms no_solution
#print axioms sums_go
#print axioms fall_sum
#print axioms faster
#print axioms falls
#print axioms root_zero
#print axioms seen_nat
#print axioms pull_nat
#print axioms pull_none
#print axioms pull_le
#print axioms seen_eq
#print axioms seen_le
#print axioms Sharp.small
#print axioms from_zero
#print axioms seen_cor
#print axioms Sharp.whole
#print axioms root_near
#print axioms goes_to
#print axioms pull_near
#print axioms pull_ge
#print axioms Sharp.falls
#print axioms fall_le
#print axioms fall_nonneg
#print axioms cor_goes
#print axioms must
end Backforth
