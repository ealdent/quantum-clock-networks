import Rises

/- The energy of the waves grows more slowly than any power of the size, for
   every solution and every kind of homogeneous space. -/
namespace Slowly
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Fixed Smooth Level Stands Slopes Undress Weigh Spread Second Rises
open scoped ContDiff

variable {n N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {C a b : ℝ} {e : Fin N → Shape n} {f v ρ : ℝ → Shape n → V}

/-- How fast the kinetic energy thins, relative to the pace. -/
noncomputable def al (w : World n V) (s : ℝ) : ℝ := (w.r + 2) / w.k * s ^ (-(1 + w.q))
noncomputable def be (w : World n V) (s : ℝ) : ℝ := (w.r + 3 + w.q) * al w s / s / w.pace s

theorem al0 {s : ℝ} (h : 0 < s) : 0 ≤ al w s := by
  have := w.r0; have := w.k0
  exact mul_nonneg (by positivity) (Real.rpow_nonneg h.le _)

theorem be0 {s : ℝ} (h : 0 < s) : 0 ≤ be w s := by
  have := w.r0; have := w.q1; have := al0 (w := w) h; have := pace_pos (w := w) h
  have : 0 ≤ w.r + 3 + w.q := by linarith
  simp only [be]; positivity

theorem pace_al {s : ℝ} (h : 0 < s) : w.pace s * al w s = (w.r + 2) / s := by
  have k0 := w.k0
  have : s⁻¹ = s ^ w.q * s ^ (-(1 + w.q)) := by rw [← Real.rpow_add h, ← Real.rpow_neg_one]; ring_nf
  simp only [World.pace, al]; rw [div_eq_mul_inv _ s, this]; field_simp

theorem pace_be {s : ℝ} (h : 0 < s) : w.pace s * be w s = (w.r + 3 + w.q) * (w.r + 2) / w.k * s ^ (-(2 + w.q)) := by
  have k0 := w.k0
  have hp := (pace_pos (w := w) h).ne'
  have : s ^ (-(2 + w.q)) = s ^ (-(1 + w.q)) / s := by rw [← Real.rpow_sub_one h.ne']; ring_nf
  simp only [be]; rw [this]; field_simp; simp only [al]; field_simp

theorem loss_al {s : ℝ} (h : 0 < s) : loss w s = al w s * thin w s := by
  have : s ^ (-(w.r + 3 + w.q)) = s ^ (-(1 + w.q)) * s ^ (-(w.r + 2)) := by rw [← Real.rpow_add h]; ring_nf
  simp only [loss, al, thin]; rw [this]; ring

/-- The rate of the energy of the waves, as a state. -/
theorem lrate_is (T : Firm w C) {s : ℝ} (h : 0 < s) (R : w.Runs (fun s => level w C s (f s)) (lrate w C f v) (lrest w C f v ρ)) (of : Ok (f s)) (ov : Ok (v s)) :
    pack (lrate w C f v s) = pack (high w C (v s)) + ((thin w s : ℝ) : ℂ) • pack (kin (v s)) - ((al w s : ℝ) : ℂ) • (((thin w s : ℝ) : ℂ) • pack (kin (f s))) := by
  ext x
  rw [(R.good h).2.2.1, sub_at, add_at, smul_at, smul_at, smul_at, (ov.high T).at_, ov.kin.at_, of.kin.at_, lrate, level, loss_al h]
  push_cast; module

theorem lrest_is (T : Firm w C) {s : ℝ} (h : 0 < s) (R : w.Runs (fun s => level w C s (f s)) (lrate w C f v) (lrest w C f v ρ)) (of : Ok (f s)) (ov : Ok (v s)) (or : Ok (ρ s)) :
    pack (lrest w C f v ρ s) = pack (level w C s (ρ s)) + ((2 * al w s : ℝ) : ℂ) • (((thin w s : ℝ) : ℂ) • pack (kin (v s))) - ((be w s : ℝ) : ℂ) • (((thin w s : ℝ) : ℂ) • pack (kin (f s))) := by
  ext x
  rw [(R.good h).2.2.2.1, sub_at, add_at, smul_at, smul_at, smul_at, smul_at, pack_at (level_top T or.1).continuous (level_bounded or.2), of.kin.at_, ov.kin.at_, lrest, loss_al h]
  simp only [be]; push_cast; module

/-- The powers of the size in the work. -/
theorem powers {s m A₁ γ : ℝ} (s1 : 1 ≤ s) (a0 : 0 ≤ a) (top : m ≤ w.q + 2) (hγ : γ = 1 / 2 * a * thin w s) :
    2 * (A₁ * s ^ (-m)) + 2 * (w.pace s * al w s) * (22 * γ + al w s ^ 2) + 2 * (w.pace s * be w s) ≤
      (2 * A₁ + 2 * (w.r + 2) * (22 * (1 / 2 * a * w.c) + ((w.r + 2) / w.k) ^ 2) + 2 * ((w.r + 3 + w.q) * (w.r + 2) / w.k)) * s ^ (-m) := by
  have s0 : 0 < s := by linarith
  have k0 := w.k0
  have r0 := w.r0
  have c0 := w.c0
  have q0 : 0 ≤ w.q := by linarith [w.q1]
  have x1 : s ^ (-1 : ℝ) * s ^ (-(w.r + 2)) ≤ s ^ (-m) := by rw [← Real.rpow_add s0]; exact less s1 (by have := w.slow; linarith)
  have x2 : s ^ (-1 : ℝ) * (s ^ (-(1 + w.q))) ^ 2 ≤ s ^ (-m) := by rw [sq, ← Real.rpow_add s0, ← Real.rpow_add s0]; exact less s1 (by linarith)
  have x3 : s ^ (-(2 + w.q)) ≤ s ^ (-m) := less s1 (by linarith)
  have y1 := mul_le_mul_of_nonneg_left x1 (by positivity : 0 ≤ 2 * (w.r + 2) * (22 * (1 / 2 * a * w.c)))
  have y2 := mul_le_mul_of_nonneg_left x2 (by positivity : 0 ≤ 2 * (w.r + 2) * ((w.r + 2) / w.k) ^ 2)
  have y3 := mul_le_mul_of_nonneg_left x3 (by positivity : 0 ≤ 2 * ((w.r + 3 + w.q) * (w.r + 2) / w.k))
  rw [pace_al s0, pace_be s0, hγ, div_eq_mul_inv (w.r + 2) s, ← Real.rpow_neg_one]
  simp only [thin, al]
  linarith

/-- The energy of the waves on their own scale, with a constant Z added. -/
noncomputable def gross (w : World n V) (C Z : ℝ) (f v : ℝ → Shape n → V) (s : ℝ) : ℝ := Holds.size w (fun s => level w C s (f s)) (lrate w C f v) s + Z

/-- What holds at every large size. -/
structure Ripe (w : World n V) (a b : ℝ) (e : Fin N → Shape n) (f v ρ : ℝ → Shape n → V) (Γ s : ℝ) : Prop where
  s1 : 1 ≤ s
  dip : Holds.dip w s ≤ 1 / 2
  g1 : 1 / 2 * b * thin w s * ∑ i, ‖pack (put (expo (e i)) (f s))‖ ^ 2 ≤ Γ
  g2 : 1 / 2 * b * thin w s * ∑ i, ‖pack (put (expo (e i)) (v s))‖ ^ 2 ≤ Γ
  th : 1 / 2 * a * thin w s ≤ 1 / 4
  a1 : al w s ≤ 1
  t1 : thin w s ≤ 1
  of : Ok (f s)
  ov : Ok (v s)
  or : Ok (ρ s)

theorem ripe (F : Fair w C a b e) (r : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Mild w f ρ A m) : ∃ Γ : ℝ, 0 ≤ Γ ∧ ∃ S, 1 ≤ S ∧ ∀ s, S ≤ s → Ripe w a b e f v ρ Γ s := by
  have r0 := w.r0
  have q1 := w.q1
  obtain ⟨Γ, Γ0, hΓ⟩ := weights F r hf Q
  have ev := ((Holds.dip_small w).and hΓ).and (((dies (1 / 2 * a * w.c) (p := -(w.r + 2)) (by linarith) (by norm_num : (0 : ℝ) < 1 / 4)).and (dies ((w.r + 2) / w.k) (p := -(1 + w.q)) (by linarith) one_pos)).and
    (dies w.c (p := -(w.r + 2)) (by linarith) one_pos))
  obtain ⟨S₀, hS⟩ := eventually_atTop.mp ev
  refine ⟨Γ, Γ0, max S₀ 1, le_max_right _ _, fun s h => ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hS s ((le_max_left _ _).trans h)
  have s1 := (le_max_right S₀ 1).trans h
  obtain ⟨of, ov, or⟩ := ok_all F.smooth r hf (by linarith : 0 < s)
  exact ⟨s1, h1, h2, h3, by simp only [thin]; linarith, h5, h6, of, ov, or⟩

variable {Γ Z s : ℝ}

theorem root {x E : ℝ} (h0 : 0 ≤ E) (h : x ^ 2 ≤ 4 * E) : x ≤ 2 * Real.sqrt E := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, Real.sq_sqrt h0]; linarith

/-- The parts of the energy are bounded by the whole. -/
theorem basic (F : Fair w C a b e) (r : w.Runs f v ρ) (hf : Sm f) (h : Ripe w a b e f v ρ Γ s) (Γ0 : 0 ≤ Γ) (ΓZ : Γ ≤ Z) :
    (0 ≤ gross w C Z f v s ∧ Z ≤ gross w C Z f v s) ∧ ‖pack (lrate w C f v s)‖ ≤ Real.sqrt (gross w C Z f v s) ∧ ‖((thin w s : ℝ) : ℂ) • pack (kin (f s))‖ ≤ 2 * Real.sqrt (gross w C Z f v s) ∧
      ‖pack (high w C (f s))‖ ≤ 2 * Real.sqrt (gross w C Z f v s) := by
  have s0 : 0 < s := by linarith [h.s1]
  have l := Holds.size_low (lifted F.toFirm r hf) s0 h.dip
  have l' : ‖pack (lrate w C f v s)‖ ^ 2 + 1 / 2 * ‖pack (level w C s (f s))‖ ^ 2 ≤ gross w C Z f v s - Z := by simp only [gross]; linarith
  have u := sq_nonneg ‖pack (lrate w C f v s)‖
  have u' := sq_nonneg ‖pack (level w C s (f s))‖
  obtain ⟨-, p2, p3⟩ := parted F s0 h.th h.of h.g1
  generalize gross w C Z f v s = E at l' ⊢
  have e0 : 0 ≤ E := by linarith
  exact ⟨⟨e0, by linarith⟩, Real.le_sqrt_of_sq_le (by linarith), root e0 (by linarith), root e0 (by linarith)⟩

/-- The work of what disturbs the energy of the waves. -/
theorem spent (F : Fair w C a b e) (r : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Mild w f ρ A m) (h : Ripe w a b e f v ρ Γ s) (Γ0 : 0 ≤ Γ) {ε : ℝ} (ε0 : 0 < ε) (hZ : Γ + 2 * (w.r + 2) * Γ / ε ≤ Z) :
    -(2 * w.pace s * (inner ℂ (pack (lrate w C f v s)) (pack (lrest w C f v ρ s))).re) ≤
      2 * (ε / s + (2 * (A * (2 * n + 3)) + 2 * (w.r + 2) * (22 * (1 / 2 * a * w.c) + ((w.r + 2) / w.k) ^ 2) + 2 * ((w.r + 3 + w.q) * (w.r + 2) / w.k)) * s ^ (-m)) * gross w C Z f v s := by
  have T := F.toFirm
  have r0 := w.r0
  have A0 := Q.A0
  have a0 := F.a0
  have s0 : 0 < s := by linarith [h.s1]
  have zz : 0 ≤ 2 * (w.r + 2) * Γ / ε := by positivity
  obtain ⟨⟨e0, eZ⟩, b1, b2, b3⟩ := basic (C := C) (Z := Z) F r hf h Γ0 (by linarith)
  have R := lifted T r hf
  have p0 := (pace_pos (w := w) s0).le
  have P : 0 < s ^ (-m) := Real.rpow_pos_of_pos s0 _
  have th0 := thin0 (w := w) s0
  obtain ⟨v1, -, v3⟩ := parted F s0 h.th h.ov h.g2
  rw [level_pack T h.ov.1 h.ov.2] at v3
  have lv := level_mild T Q h.s1 h.t1 h.of h.or
  have ff := low_norm T (top_two h.of.1) h.of.2
  rw [lrate_is T s0 R h.of h.ov] at b1
  rw [lrate_is T s0 R h.of h.ov, lrest_is T s0 R h.of h.ov h.or]
  generalize gross w C Z f v s = E at e0 eZ b1 b2 b3 ⊢
  have N0 := Real.sqrt_nonneg E
  have N2 := Real.sq_sqrt e0
  have h5 : w.pace s * ‖pack (level w C s (ρ s))‖ ≤ A * (2 * n + 3) * s ^ (-m) * (2 * Real.sqrt E) := by
    refine lv.trans ?_
    rw [norm_smul, norm_real, Real.norm_of_nonneg th0] at b2
    have i1 : ‖pack (high w C (f s))‖ + (n + 1) * (thin w s * ‖pack (kin (f s))‖ + ‖pack (f s)‖) ≤ (2 * n + 3) * (2 * Real.sqrt E) := by
      have : ((n : ℝ) + 1) * (thin w s * ‖pack (kin (f s))‖ + ‖pack (f s)‖) ≤ (n + 1) * (4 * Real.sqrt E) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left i1 (mul_nonneg A0 P.le)
    linarith
  have wk := worked (R := pack (level w C s (ρ s))) (A := A * (2 * n + 3) * s ^ (-m)) p0 (al0 (w := w) s0) h.a1 (be0 (w := w) s0) (by positivity : 0 ≤ 1 / 2 * a * thin w s) N0 (by rw [N2]; linarith) b1 b2 v1 v3 h5
  rw [N2] at wk
  refine wk.trans ?_
  have pw := mul_le_mul_of_nonneg_right (powers (w := w) (A₁ := A * (2 * n + 3)) h.s1 a0 Q.top rfl) e0
  have h7 : 2 * (w.pace s * al w s) * Γ ≤ ε / s * E := by
    rw [pace_al s0]
    have : 2 * (w.r + 2) * Γ ≤ ε * E := by
      have h8 : 2 * (w.r + 2) * Γ / ε ≤ E := by linarith
      rw [div_le_iff₀ ε0] at h8; linarith
    calc 2 * ((w.r + 2) / s) * Γ = 2 * (w.r + 2) * Γ / s := by ring
      _ ≤ ε * E / s := div_le_div_of_nonneg_right this s0.le
      _ = _ := by ring
  linarith

/-- The shape energy of the rate is bounded by the whole too. -/
theorem after (F : Fair w C a b e) (r : w.Runs f v ρ) (hf : Sm f) (h : Ripe w a b e f v ρ Γ s) (Γ0 : 0 ≤ Γ) (ΓZ : Γ ≤ Z) : ‖pack (high w C (v s))‖ ≤ 5 * Real.sqrt (gross w C Z f v s) := by
  have T := F.toFirm
  have s0 : 0 < s := by linarith [h.s1]
  obtain ⟨⟨e0, eZ⟩, b1, b2, b3⟩ := basic (C := C) (Z := Z) F r hf h Γ0 ΓZ
  obtain ⟨-, -, v3⟩ := parted F s0 h.th h.ov h.g2
  have hv : pack (level w C s (v s)) = pack (lrate w C f v s) + ((al w s : ℝ) : ℂ) • (((thin w s : ℝ) : ℂ) • pack (kin (f s))) := by rw [lrate_is T s0 (lifted T r hf) h.of h.ov, level_pack T h.ov.1 h.ov.2]; abel
  have lv : ‖pack (level w C s (v s))‖ ≤ 3 * Real.sqrt (gross w C Z f v s) := by
    rw [hv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_real, Real.norm_of_nonneg (al0 s0)]
    have := mul_le_mul h.a1 b2 (norm_nonneg _) zero_le_one
    linarith
  generalize gross w C Z f v s = E at e0 eZ lv ⊢
  have N0 := Real.sqrt_nonneg E
  have N2 := Real.sq_sqrt e0
  have l2 := pow_le_pow_left₀ (norm_nonneg _) lv 2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith)

/-- **The energy of the waves grows more slowly than any power of the size.** This
    holds for every smooth solution if the energy of the shape is fair. -/
theorem slowly (F : Fair w C a b e) (r : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Mild w f ρ A m) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ s in atTop, ‖pack (high w C (f s))‖ ≤ M * s ^ ε ∧ ‖pack (high w C (v s))‖ ≤ M * s ^ ε ∧ thin w s * ‖pack (kin (f s))‖ ≤ M * s ^ ε := by
  have r0 := w.r0
  have k0 := w.k0
  have c0 := w.c0
  have q1 := w.q1
  have A0 := Q.A0
  have a0 := F.a0
  obtain ⟨Γ, Γ0, S, S1, big⟩ := ripe F r hf Q
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Γ + 2 * (w.r + 2) * Γ / ε := ⟨_, rfl⟩
  have zz : 0 ≤ 2 * (w.r + 2) * Γ / ε := by positivity
  have ΓZ : Γ ≤ Z := by linarith
  have q3 : 0 ≤ w.r + 3 + w.q := by linarith
  have key := fun t (ht : S ≤ t) => grows (lifted F.toFirm r hf) (A := 2 * (A * (2 * n + 3)) + 2 * (w.r + 2) * (22 * (1 / 2 * a * w.c) + ((w.r + 2) / w.k) ^ 2) + 2 * ((w.r + 3 + w.q) * (w.r + 2) / w.k)) (g := ε) (Z := Z)
    Q.one (by positivity) ε0.le (Γ0.trans ΓZ) S1 (fun s h => (big s h).dip) ht fun s hs => spent F r hf Q (big s hs.1) Γ0 ε0 hZ.ge
  obtain ⟨K, K0, hK⟩ : ∃ K, 0 ≤ K ∧ ∀ t, S ≤ t → gross w C Z f v t ≤ K * t ^ (2 * ε) :=
    ⟨_, mul_nonneg (Real.exp_pos _).le (basic (C := C) (Z := Z) F r hf (big S le_rfl) Γ0 ΓZ).1.1, key⟩
  refine ⟨5 * Real.sqrt K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop S] with s h
  have B := big s h
  have s0 : 0 < s := by linarith [B.s1]
  have P : 0 < s ^ ε := Real.rpow_pos_of_pos s0 _
  obtain ⟨-, -, b2, b3⟩ := basic (C := C) (Z := Z) F r hf B Γ0 ΓZ
  have b4 := after (C := C) F r hf B Γ0 ΓZ
  have rt : Real.sqrt (gross w C Z f v s) ≤ Real.sqrt K * s ^ ε := by
    have : K * s ^ (2 * ε) = (Real.sqrt K * s ^ ε) ^ 2 := by rw [mul_pow, Real.sq_sqrt K0, ← Real.rpow_natCast (s ^ ε), ← Real.rpow_mul s0.le]; congr 2; push_cast; ring
    have k := hK s h
    rw [this] at k
    exact (Real.sqrt_le_sqrt k).trans (le_of_eq (Real.sqrt_sq (by positivity)))
  have sK := mul_nonneg (Real.sqrt_nonneg K) P.le
  rw [norm_smul, norm_real, Real.norm_of_nonneg (thin0 s0)] at b2
  exact ⟨by linarith, by linarith, by linarith⟩

#print axioms powers
#print axioms spent
#print axioms slowly
end Slowly
