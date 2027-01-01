import Abides

/- **The energy of all waves dies out like 1/s**, for waves of any kind that come in for ever. The bound on
   how far each wave leaves its quiet state gives a bound on the energy of all waves, and this one
   gives a better bound on each wave. If the coupling is below one, the two bounds close. -/
namespace Closes
open Filter Topology Complex Bracket Comoving Excited Guests Abides ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Bounds for both parts on a range D of sizes: N for their length, R/s for the energy of all waves on
    them, and r R/s² for its rate of change. -/
def Bounds (W : Host F) (a : Bool → ℝ → F) (N R : ℝ) (D : Set ℝ) : Prop :=
  ∀ σ, ∀ s ∈ D, ‖a σ s‖ ≤ N ∧ ‖W.K s (a σ s)‖ ≤ R / s ∧ ‖W.K' s (a σ s)‖ ≤ W.r * R / s ^ 2

/-- The energy of the matter in units of the pace. -/
noncomputable def heat (W : Host F) : ℝ := ‖W.H‖ / W.k ^ 2
/-- What one part adds to the other is at most (fromR R + fromN N)/s². Here u is one over the size at the start. -/
noncomputable def fromR (W : Host F) (u : ℝ) : ℝ := 2 * W.r + 16 / 3 * heat W * u ^ 2
noncomputable def fromN (W : Host F) (u : ℝ) : ℝ := 4 / 3 * (heat W * u) + 8 / 3 * (W.r / 2 + 2 * heat W * u ^ 2) * (heat W * u)
/-- Wave j leaves its quiet state by at most `leaves`/S j. -/
noncomputable def leaves (W : Host F) (N R u : ℝ) : ℝ :=
  N / u + W.k * W.η * (R + (heat W * u + W.κ) * N) + (fromR W u * R + fromN W u * N)
/-- The next bound for the energy of all waves. -/
noncomputable def nextR (W : Host F) (N R u : ℝ) : ℝ := 2 * W.α * leaves W N R u + W.β * N

/-- At the size s all waves that have not come in are in their quiet states. -/
def Rest (W : Host F) (x y : ℝ → F) (s : ℝ) : Prop := ∀ σ j, s < W.S j → W.q σ j s (x s) = 0 ∧ W.q σ j s (y s) = 0

theorem heat0 (W : Host F) : 0 ≤ heat W := by unfold heat; positivity

variable [CompleteSpace F] {W : Host F} {x y : ℝ → F} {s₁ : ℝ} {B B' : ℝ → F →L[ℂ] F}

theorem from0 (h : W.Holds) {u : ℝ} (u0 : 0 ≤ u) : 0 ≤ fromR W u ∧ 0 ≤ fromN W u := by
  have := heat0 W; have := h.r0
  unfold fromR fromN; exact ⟨by positivity, by positivity⟩

theorem Q_on (h : W.Holds) {s N R : ℝ} (hs : W.s₀ ≤ s) {g : F} (h1 : ‖g‖ ≤ N) (h2 : ‖W.K s g‖ ≤ R / s) (h3 : ‖W.K' s g‖ ≤ W.r * R / s ^ 2) :
    ‖W.Q s g‖ ≤ (R + heat W * (1 / s) * N) / s ∧ ‖W.Q' s g‖ ≤ (W.r * R + 2 * heat W * (1 / s) * N) / s ^ 2 := by
  have p := h.pos hs; have kp := h.k0
  have hg : ‖W.H g‖ ≤ ‖W.H‖ * N := (W.H.le_opNorm g).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  unfold Host.Q Host.Q' heat
  simp only [add_apply, smul_apply]
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ R / s + 1 / (W.k * s) ^ 2 * (‖W.H‖ * N) := add_le_add h2 (mul_le_mul_of_nonneg_left hg (by positivity))
      _ = _ := by field_simp
  · refine (norm_add_le _ _).trans ?_
    have e : ‖((-2 / (W.k ^ 2 * s ^ 3) : ℝ) : ℂ)‖ = 2 / (W.k ^ 2 * s ^ 3) := by
      rw [norm_real, neg_div, norm_neg, Real.norm_of_nonneg (by positivity)]
    rw [norm_smul, e]
    calc _ ≤ W.r * R / s ^ 2 + 2 / (W.k ^ 2 * s ^ 3) * (‖W.H‖ * N) := add_le_add h3 (mul_le_mul_of_nonneg_left hg (by positivity))
      _ = _ := by field_simp

theorem ε_half (h : W.Holds) : W.ε ≤ 1 / 2 := by
  have := h.small
  have : 0 ≤ 1 / (W.k * W.s₀) ^ 2 * ‖W.H‖ := by positivity
  linarith

theorem rate_le (h : W.Holds) {s : ℝ} (hs : W.s₀ ≤ s) : ‖W.Q' s‖ ≤ (W.r / 2 + 2 * heat W * (1 / s) ^ 2) / s := by
  have p := h.pos hs; have kp := h.k0; have rp := h.r0
  have e : ‖((-2 / (W.k ^ 2 * s ^ 3) : ℝ) : ℂ)‖ = 2 / (W.k ^ 2 * s ^ 3) := by
    rw [norm_real, neg_div, norm_neg, Real.norm_of_nonneg (by positivity)]
  have b := ε_half h
  unfold Host.Q' heat
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, e]
  calc _ ≤ W.r * (1 / 2) / s + 2 / (W.k ^ 2 * s ^ 3) * ‖W.H‖ := by
        refine add_le_add ((h.K_le hs).2.trans ?_) le_rfl
        gcongr
    _ = _ := by field_simp

/-- **What one part adds to the other.** -/
theorem added (h : W.Holds) (r : Root W B B') {s N R : ℝ} (hs₁ : W.s₀ ≤ s₁) (hs : s₁ ≤ s) (N0 : 0 ≤ N) (b : Bounds W (part B x y) N R {s}) :
    ‖B' s (x s)‖ ≤ (fromR W (1 / s₁) * R + fromN W (1 / s₁) * N) / s ^ 2 := by
  have hs0 := hs₁.trans hs
  have p := h.pos hs0; have p1 := h.pos hs₁; have rp := h.r0; have η0 := heat0 W
  obtain ⟨_, sq, near, hB, _⟩ := r s hs0
  have half : ∀ T : F →L[ℂ] F, ∀ c : ℝ, (∀ σ, ‖T (part B x y σ s)‖ ≤ c) → ‖T (B s (x s))‖ ≤ c := fun T c hT => by
    rw [both B x y s, map_smul, map_add, norm_smul]
    have h1 := norm_add_le (T (part B x y true s)) (T (part B x y false s))
    have h2 := hT true
    have h3 := hT false
    norm_num; linarith
  have q := fun σ => Q_on h hs0 (b σ s rfl).1 (b σ s rfl).2.1 (b σ s rfl).2.2
  have b1 := half (W.Q s) _ fun σ => (q σ).1
  have b2 := half (W.Q' s) _ fun σ => (q σ).2
  have b3 := rate_le h hs0
  have w1 : 1 / s ≤ 1 / s₁ := one_div_le_one_div_of_le p1 hs
  have w0 : 0 ≤ 1 / s := by positivity
  set w := 1 / s₁
  have w0' : 0 ≤ w := w0.trans w1
  calc _ ≤ 2 / 3 * ‖W.Q' s (B s (x s))‖ + 8 / 3 * ‖W.Q' s‖ * ‖W.Q s (B s (x s))‖ := Rooted.adds near sq hB (x s)
    _ ≤ 2 / 3 * ((W.r * R + 2 * heat W * w * N) / s ^ 2) + 8 / 3 * ((W.r / 2 + 2 * heat W * w ^ 2) / s) * ((R + heat W * w * N) / s) := by
      have c1 : (W.r * R + 2 * heat W * (1 / s) * N) / s ^ 2 ≤ (W.r * R + 2 * heat W * w * N) / s ^ 2 := by gcongr
      have c2 : (W.r / 2 + 2 * heat W * (1 / s) ^ 2) / s ≤ (W.r / 2 + 2 * heat W * w ^ 2) / s := by gcongr
      have c3 : (R + heat W * (1 / s) * N) / s ≤ (R + heat W * w * N) / s := by gcongr
      gcongr
      · exact b2.trans c1
      · exact b3.trans c2
      · exact b1.trans c3
    _ = _ := by unfold fromR fromN; field_simp; ring

/-- **How far one wave leaves its quiet state**, for all sizes after it has come in. The bound falls like one over
    the size at which the wave comes in. -/
theorem each (h : W.Holds) (r : Root W B B') (S : Solves W x y s₁) (still : Rest W x y s₁) {t N R : ℝ} (R0 : 0 ≤ R) (st : s₁ ≤ t) (b : Bounds W (part B x y) N R (Set.Icc s₁ t))
    (σ : Bool) {j : ℕ} (l : W.S j ≤ t) : ‖W.q σ j t (part B x y σ t)‖ ≤ leaves W N R (1 / s₁) / W.S j := by
  have p1 := h.pos S.start; have kp := h.k0; have rp := h.r0; have h0 := heat0 W; have κ0 := h.κ0; have Sp := h.Spos j; have η0 := h.η0
  have N0 : 0 ≤ N := (norm_nonneg _).trans (b true s₁ ⟨le_rfl, st⟩).1
  set a := part B x y σ with ha
  set u := 1 / s₁ with hu
  have u0 : 0 < u := by positivity
  set Φ := fromR W u * R + fromN W u * N with hΦ
  have Φ0 : 0 ≤ Φ := by obtain ⟨_, _⟩ := from0 h u0.le; positivity
  set X := R + (heat W * u + W.κ) * N with hX
  have X0 : 0 ≤ X := by positivity
  set sa := max s₁ (W.S j) with hsa
  have a1 : s₁ ≤ sa := le_max_left _ _
  have a2 : W.S j ≤ sa := le_max_right _ _
  have a3 : sa ≤ t := max_le st l
  have pa := p1.trans_le a1
  have mv := (moves r S σ).later a1
  have aA := (h.along σ j).later (S.start.trans a1)
  -- at the start
  have start : ‖W.q σ j sa (a sa)‖ ≤ N / u / W.S j := by
    rcases le_or_gt (W.S j) s₁ with c | c
    · have e : sa = s₁ := max_eq_left c
      rw [e]
      calc _ ≤ N := ((h.asks σ j s₁ S.start).on _).trans (b σ s₁ ⟨le_rfl, st⟩).1
        _ ≤ _ := by
          rw [le_div_iff₀ Sp, hu, div_div_eq_mul_div, div_one]
          exact mul_le_mul_of_nonneg_left c N0
    · have e : sa = W.S j := max_eq_right c.le
      have z := part_still (τ := σ) h r (S.start.trans a1) e.le (S.start.trans_lt c) (stays h S a1 e.le c (still σ j c))
      rw [ha, z, norm_zero]; positivity
  have rate : ∀ s ∈ Set.Ico sa t, ‖rest (W.q σ j) B W.Q (W.pace σ) a s + W.q σ j s (B' s (x s))‖ ≤ W.k * X * W.c j s + Φ / s ^ 2 := fun s hs => by
    have h1s := a1.trans hs.1
    have hs0 := S.start.trans h1s
    have sp := h.pos hs0
    have ws : 1 / s ≤ u := one_div_le_one_div_of_le p1 h1s
    have bs := b σ s ⟨h1s, hs.2.le⟩
    have c0 := h.c0 j hs0
    obtain ⟨q1, q2⟩ := h.q_le σ j hs0
    have h3 := (Q_on h hs0 bs.1 bs.2.1 bs.2.2).1
    have pa : |W.pace σ s| = W.k * s := by rw [Host.pace, abs_mul, way_abs, one_mul, abs_of_pos (by positivity)]
    have r1 : ‖rest (W.q σ j) B W.Q (W.pace σ) a s‖ ≤ W.k * X * W.c j s := by
      calc _ ≤ |W.pace σ s| * (‖br (W.q σ j s) (W.Q s)‖ * ‖W.Q s (a s)‖ + 1 / 2 * ‖br (W.Q s) (br (W.q σ j s) (W.Q s))‖ * ‖a s‖) := rest_le mv hs.1
        _ ≤ W.k * s * (W.c j s * ((R + heat W * (1 / s) * N) / s) + 1 / 2 * (2 * W.c j s ^ 2) * N) := by
          rw [pa]
          refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul q1 h3 (norm_nonneg _) c0) ?_) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left q2 (by norm_num)) bs.1 (norm_nonneg _) (by positivity)
        _ = W.k * W.c j s * (R + heat W * (1 / s) * N + s * W.c j s * N) := by field_simp
        _ ≤ W.k * W.c j s * (R + heat W * u * N + W.κ * N) := by
          have := h.turn j s hs0
          gcongr
        _ = _ := by rw [hX]; ring
    have r2 : ‖W.q σ j s (B' s (x s))‖ ≤ Φ / s ^ 2 :=
      ((h.asks σ j s hs0).on _).trans (added h r S.start h1s N0 (fun τ s' hs' => by rw [Set.mem_singleton_iff.mp hs']; exact b τ s ⟨h1s, hs.2.le⟩))
    exact (norm_add_le _ _).trans (add_le_add r1 r2)
  have G := grows (g := fun s => W.q σ j s (a s)) (r := fun s => rest (W.q σ j) B W.Q (W.pace σ) a s + W.q σ j s (B' s (x s))) (B := B) (ω := W.pace σ)
    (R := fun s => -(W.k * X * W.T j s) + -(Φ * s⁻¹)) (ρ := fun s => W.k * X * W.c j s + Φ / s ^ 2) a3
    (((aA.cont).mono Set.Icc_subset_Ici_self).clm_apply (mv.cont.mono Set.Icc_subset_Ici_self)) (fun s hs => (carried mv aA hs.1).mono (Set.Ici_subset_Ici.mpr hs.1))
    (fun s hs => mv.symm s hs.1) rate
    ((continuousOn_const.mul fun s hs => ((h.tail j s (S.start.trans (a1.trans hs.1))).continuousWithinAt.mono fun v hv => S.start.trans (a1.trans hv.1))).neg.add
      ((continuousOn_const.mul (continuousOn_inv₀.mono fun s' hs' => (pa.trans_le hs'.1).ne')).neg))
    (fun s hs => by
      have hs0 := S.start.trans (a1.trans hs.1)
      have d1 := (((h.tail j s hs0).mono (Set.Ici_subset_Ici.mpr hs0)).const_mul (W.k * X)).neg
      have d2 := ((hasDerivAt_inv (h.pos hs0).ne').const_mul Φ).neg.hasDerivWithinAt (s := Set.Ici s)
      exact (d1.add d2).congr_deriv (by ring))
  have g1 := h.gather j sa a2
  have g2 := h.tail0 j t (S.start.trans st)
  have g3 : sa⁻¹ ≤ (W.S j)⁻¹ := inv_anti₀ Sp a2
  have g4 : 0 ≤ Φ * t⁻¹ := by have := p1.trans_le st; positivity
  have g5 : 0 ≤ W.k * X * W.T j t := by positivity
  have g6 : W.k * X * W.T j sa ≤ W.k * X * (W.η / W.S j) := by gcongr
  have g7 : Φ * sa⁻¹ ≤ Φ * (W.S j)⁻¹ := by gcongr
  have e : leaves W N R u / W.S j = N / u / W.S j + W.k * X * (W.η / W.S j) + Φ * (W.S j)⁻¹ := by unfold leaves; rw [← hΦ, ← hX]; ring
  rw [e]; linarith

/-- **The energy of all waves** on one part of the solution. The operators may be the energies of the waves or their rates of
    change, which are smaller by l. -/
theorem all_waves (h : W.Holds) (r : Root W B B') (S : Solves W x y s₁) (still : Rest W x y s₁) {t N R : ℝ} (R0 : 0 ≤ R) (st : s₁ ≤ t) (b : Bounds W (part B x y) N R (Set.Icc s₁ t))
    (σ : Bool) {l : ℝ} (l0 : 0 ≤ l) {v : ℕ → F →L[ℂ] F} (sv : ∀ j, star (v j) = v j) (cv : ∀ j, Centred (W.q σ j t) (v j)) (vv : ∀ i j, i ≠ j → Commute (v i) (v j))
    (qv : ∀ i j, i ≠ j → Commute (W.q σ i t) (v j)) (late : ∀ j, t < W.S j → v j = 0) (hv : ∀ j, ‖v j‖ ≤ l * W.c j t) :
    ‖(∑ j ∈ Finset.range (W.count t), v j) (part B x y σ t)‖ ≤ l * (nextR W N R (1 / s₁) / t) := by
  have ht := S.start.trans st
  have tp := h.pos ht; have p1 := h.pos S.start; have h0 := heat0 W; have κ0 := h.κ0; have η0 := h.η0; have kp := h.k0; have β0 := h.β0
  have N0 : 0 ≤ N := (norm_nonneg _).trans (b true s₁ ⟨le_rfl, st⟩).1
  set A := leaves W N R (1 / s₁) with hA
  have A0 : 0 ≤ A := by
    obtain ⟨_, _⟩ := from0 h (u := 1 / s₁) (by positivity)
    rw [hA]; unfold leaves; positivity
  refine (Excited.on_state (q := fun j => W.q σ j t) (fun j => h.asks σ j t ht) sv cv vv qv (fun i j ne => h.qq σ i j ne t ht) (W.count t) (part B x y σ t)).trans ?_
  have one : ∑ j ∈ Finset.range (W.count t), ‖v j‖ * ‖W.q σ j t (part B x y σ t)‖ ≤ l * (A * (W.α / t)) := by
    calc _ ≤ ∑ j ∈ Finset.range (W.count t), l * A * (W.c j t / W.S j) := Finset.sum_le_sum fun j _ => by
          have c0 := h.c0 j ht; have Sp := h.Spos j
          rcases le_or_gt (W.S j) t with c | c
          · calc _ ≤ l * W.c j t * (A / W.S j) := mul_le_mul (hv j) (each h r S still R0 st b σ c) (norm_nonneg _) (by positivity)
              _ = _ := by ring
          · rw [late j c, norm_zero, zero_mul]; positivity
      _ = l * A * ∑ j ∈ Finset.range (W.count t), W.c j t / W.S j := by rw [Finset.mul_sum]
      _ ≤ l * A * (W.α / t) := mul_le_mul_of_nonneg_left (h.sum₁ t ht) (by positivity)
      _ = _ := by ring
  have two : Real.sqrt (∑ j ∈ Finset.range (W.count t), ‖v j‖ ^ 2) ≤ l * (W.β / t) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ l * (W.β / t))]
    refine Real.sqrt_le_sqrt ?_
    calc _ ≤ ∑ j ∈ Finset.range (W.count t), l ^ 2 * W.c j t ^ 2 := Finset.sum_le_sum fun j _ => (pow_le_pow_left₀ (norm_nonneg _) (hv j) 2).trans (by rw [mul_pow])
      _ = l ^ 2 * ∑ j ∈ Finset.range (W.count t), W.c j t ^ 2 := by rw [Finset.mul_sum]
      _ ≤ l ^ 2 * (W.β / t) ^ 2 := mul_le_mul_of_nonneg_left (h.sum₂ t ht) (by positivity)
      _ = _ := by ring
  have na := (b σ t ⟨st, le_rfl⟩).1
  calc _ ≤ 2 * (l * (A * (W.α / t))) + l * (W.β / t) * N := add_le_add (mul_le_mul_of_nonneg_left one (by norm_num)) (mul_le_mul two na (norm_nonneg _) (by positivity))
    _ = _ := by unfold nextR; rw [← hA]; ring

/-- **From one pair of bounds to the next.** -/
theorem better (h : W.Holds) (r : Root W B B') (S : Solves W x y s₁) (still : Rest W x y s₁) {t N R n : ℝ} (R0 : 0 ≤ R) (hn : ∀ σ, ‖part B x y σ s₁‖ ≤ n)
    (b : Bounds W (part B x y) N R (Set.Icc s₁ t)) :
    Bounds W (part B x y) (n + 1 / s₁ * (fromR W (1 / s₁) * R + fromN W (1 / s₁) * N)) (nextR W N R (1 / s₁)) (Set.Icc s₁ t) := fun σ s hs => by
  have st := hs.1
  have ht := S.start.trans st
  have sp := h.pos ht; have p1 := h.pos S.start; have rp := h.r0; have η0 := heat0 W
  have N0 : 0 ≤ N := (norm_nonneg _).trans (b true s hs).1
  have bs : Bounds W (part B x y) N R (Set.Icc s₁ s) := fun τ s' hs' => b τ s' ⟨hs'.1, hs'.2.trans hs.2⟩
  refine ⟨?_, ?_, ?_⟩
  · set Φ := fromR W (1 / s₁) * R + fromN W (1 / s₁) * N with hΦ
    have Φ0 : 0 ≤ Φ := by obtain ⟨_, _⟩ := from0 h (u := 1 / s₁) (by positivity); positivity
    have mv := moves r S σ
    have G := grows (g := part B x y σ) (r := fun s => B' s (x s)) (B := B) (ω := W.pace σ) (R := fun s => -(Φ * s⁻¹)) (ρ := fun s => Φ / s ^ 2) st
      (mv.cont.mono Set.Icc_subset_Ici_self) (fun s' hs' => (mv.rate s' hs'.1).mono (Set.Ici_subset_Ici.mpr hs'.1)) (fun s' hs' => mv.symm s' hs'.1)
      (fun s' hs' => added h r S.start hs'.1 N0 fun τ s'' hs'' => by rw [Set.mem_singleton_iff.mp hs'']; exact bs τ s' ⟨hs'.1, hs'.2.le⟩)
      ((continuousOn_const.mul (continuousOn_inv₀.mono fun s' hs' => (p1.trans_le hs'.1).ne')).neg)
      (fun s' hs' => by
        have := ((hasDerivAt_inv (p1.trans_le hs'.1).ne').const_mul Φ).neg
        exact (this.congr_deriv (by ring)).hasDerivWithinAt)
    have : 0 ≤ Φ * s⁻¹ := by positivity
    have := hn σ
    simp only [one_div] at G ⊢
    linarith
  · have := all_waves h r S still R0 st bs σ zero_le_one (v := fun j => W.w j s) (fun j => h.selfw j s ht) (fun j => h.centred σ j s ht) (fun i j ne => h.ww i j ne s s ht ht)
      (fun i j ne => h.qw σ i j ne s s ht ht) (fun j l => (h.away ht l).1) (fun j => by rw [one_mul]; exact h.size j s ht)
    rw [one_mul] at this; exact this
  · have := all_waves h r S still R0 st bs σ (l := W.r / s) (by positivity) (v := fun j => W.w' j s) (fun j => h.selfw' j ht) (fun j => h.centred_change σ j ht) (fun i j ne => h.ww' ne ht)
      (fun i j ne => h.qw' σ ne ht) (fun j l => (h.away ht l).2) (fun j => h.size' j s ht)
    exact this.trans (le_of_eq (by field_simp))

/-- **How strongly the waves act back on themselves.** -/
noncomputable def coupling (W : Host F) : ℝ := 2 * W.α * (W.k * W.η + 6 * W.r)

noncomputable def factor₁ (W : Host F) (u : ℝ) : ℝ :=
  2 * W.α * (4 * W.r + W.k * W.η * (1 + 4 * W.r * u * (heat W * u + W.κ)) + (fromR W u + 4 * W.r * u * fromN W u)) + 4 * W.r * u * W.β
noncomputable def factor₂ (W : Host F) (u : ℝ) : ℝ := fromR W u / (4 * W.r) + u * fromN W u

omit [CompleteSpace F] in
theorem next₁ (W : Host F) {u : ℝ} (u0 : u ≠ 0) (r0 : W.r ≠ 0) (N : ℝ) : nextR W N (N / (4 * W.r * u)) u = N / (4 * W.r * u) * factor₁ W u := by
  unfold nextR factor₁ leaves; field_simp

omit [CompleteSpace F] in
theorem next₂ (W : Host F) {u : ℝ} (u0 : u ≠ 0) (r0 : W.r ≠ 0) (N : ℝ) : u * (fromR W u * (N / (4 * W.r * u)) + fromN W u * N) = N * factor₂ W u := by
  unfold factor₂; field_simp

omit [CompleteSpace F] in
/-- If the coupling is below one, the bounds improve each other from some size on. -/
theorem late_enough (W : Host F) (r0 : 0 < W.r) (c : coupling W < 1) : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∃ u₀ > 0, ∀ u, 0 < u → u ≤ u₀ → factor₁ W u ≤ θ ∧ factor₂ W u ≤ θ := by
  obtain ⟨θ, h1, h2⟩ := exists_between (max_lt c (by norm_num : (1 / 2 : ℝ) < 1))
  have c1 : Continuous (factor₁ W) := by unfold factor₁ fromR fromN; fun_prop
  have c2 : Continuous (factor₂ W) := by unfold factor₂ fromR fromN; fun_prop
  have v1 : factor₁ W 0 = coupling W := by unfold factor₁ fromR coupling; ring
  have v2 : factor₂ W 0 = 1 / 2 := by unfold factor₂ fromR; field_simp; ring
  have e1 : ∀ᶠ u in 𝓝 (0 : ℝ), factor₁ W u < θ := (c1.tendsto 0).eventually_lt_const (by rw [v1]; exact (le_max_left _ _).trans_lt h1)
  have e2 : ∀ᶠ u in 𝓝 (0 : ℝ), factor₂ W u < θ := (c2.tendsto 0).eventually_lt_const (by rw [v2]; exact (le_max_right _ _).trans_lt h1)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.mp (e1.and e2)
  refine ⟨θ, le_trans (by norm_num) ((le_max_right _ _).trans h1.le), h2, ε / 2, by positivity, fun u w0 wε => ?_⟩
  have := hε (y := u) (by rw [Real.dist_eq, sub_zero, abs_of_pos w0]; linarith)
  exact ⟨this.1.le, this.2.le⟩

theorem mono (h : W.Holds) {a : Bool → ℝ → F} {N N' R R' : ℝ} {D : Set ℝ} (hD : ∀ s ∈ D, W.s₀ ≤ s) (b : Bounds W a N R D) (hN : N ≤ N') (hR : R ≤ R') : Bounds W a N' R' D := fun σ s hs => by
  obtain ⟨b1, b2, b3⟩ := b σ s hs
  have sp := h.pos (hD s hs); have rp := h.r0
  exact ⟨b1.trans hN, b2.trans (by gcongr), b3.trans (by gcongr)⟩

/-- **The bounds close.** From some size s₂ on, both parts stay bounded, and the energy of all waves on them
    is at most R/s, for ever. At the start all waves from some number on are quiet, and all others may be
    in any state together with the matter. -/
theorem settles (h : W.Holds) (c : coupling W < 1) (r : Root W B B') (S : Solves W x y s₁) {o : ℕ} (still : Still W x y s₁ o) :
    ∃ s₂, s₁ ≤ s₂ ∧ Rest W x y s₂ ∧ ∃ N R, 0 ≤ N ∧ 0 ≤ R ∧ Bounds W (part B x y) N R (Set.Ici s₂) := by
  have rp := h.r0
  obtain ⟨θ, θ0, θ1, w₀, w₀p, hw⟩ := late_enough W rp c
  set m := ∑ j ∈ Finset.range o, W.S j with hm
  set s₂ := max s₁ (max (1 / w₀) m) with hs₂
  have l1 : s₁ ≤ s₂ := le_max_left _ _
  have l2 : 1 / w₀ ≤ s₂ := (le_max_left _ _).trans (le_max_right _ _)
  have l3 : m ≤ s₂ := (le_max_right _ _).trans (le_max_right _ _)
  have S₂ := S.later l1
  have p2 := h.pos S₂.start
  have still₂ : Rest W x y s₂ := fun σ j l => stays h S l1 l.le (l1.trans_lt l) (still σ j (by
    by_contra n; push_neg at n
    exact absurd ((Finset.single_le_sum (f := W.S) (fun i _ => (h.Spos i).le) (Finset.mem_range.mpr n)).trans l3) (not_le.mpr l)))
  set w := 1 / s₂ with hwdef
  have wp : 0 < w := by positivity
  have ww : w ≤ w₀ := by rw [hwdef, div_le_iff₀ p2]; rw [div_le_iff₀ w₀p] at l2; linarith
  obtain ⟨f1, f2⟩ := hw w wp ww
  set n := ‖part B x y true s₂‖ + ‖part B x y false s₂‖ with hn
  have hn' : ∀ σ, ‖part B x y σ s₂‖ ≤ n := fun σ => by
    have := norm_nonneg (part B x y true s₂); have := norm_nonneg (part B x y false s₂)
    cases σ <;> linarith
  have n0 : 0 ≤ n := (norm_nonneg _).trans (hn' true)
  have t1 : 0 < 1 - θ := by linarith
  set N := (n + 1) / (1 - θ) with hN
  have Np : 0 < N := by positivity
  set R := N / (4 * W.r * w) with hR
  have Rp : 0 < R := by positivity
  refine ⟨s₂, l1, still₂, N, R, Np.le, Rp.le, fun σ t ht => ?_⟩
  have dom : ∀ s ∈ Set.Icc s₂ t, W.s₀ ≤ s := fun s hs => S₂.start.trans hs.1
  -- one step
  have step : ∀ l : ℝ, 0 ≤ l → Bounds W (part B x y) (l * N) (l * R) (Set.Icc s₂ t) → Bounds W (part B x y) ((1 + θ * (l - 1)) * N) ((1 + θ * (l - 1)) * R) (Set.Icc s₂ t) := fun l l0 b => by
    have g := better h r S₂ still₂ (by positivity) hn' b
    have eR : l * R = l * N / (4 * W.r * w) := by rw [hR]; ring
    rw [← hwdef, eR] at g
    rw [next₁ W wp.ne' rp.ne', next₂ W wp.ne' rp.ne'] at g
    refine mono h dom g ?_ ?_
    · have e : N * (1 - θ) = n + 1 := by rw [hN]; field_simp
      have := mul_le_mul_of_nonneg_left f2 (by positivity : 0 ≤ l * N)
      nlinarith
    · rw [show l * N / (4 * W.r * w) = l * R by rw [hR]; ring]
      have := mul_le_mul_of_nonneg_left f1 (by positivity : 0 ≤ l * R)
      nlinarith
  -- a first bound
  have first : ∃ l : ℝ, 1 ≤ l ∧ Bounds W (part B x y) (l * N) (l * R) (Set.Icc s₂ t) := by
    have bd : ∀ τ, ∃ C, ∀ s ∈ Set.Icc s₂ t, ‖part B x y τ s‖ ≤ C := fun τ =>
      isCompact_Icc.exists_bound_of_continuousOn ((moves r S₂ τ).cont.mono Set.Icc_subset_Ici_self)
    choose C hC using bd
    set D := |C true| + |C false| with hD
    have hD' : ∀ τ, ∀ s ∈ Set.Icc s₂ t, ‖part B x y τ s‖ ≤ D := fun τ s hs => by
      refine (hC τ s hs).trans ?_
      have := abs_nonneg (C true); have := abs_nonneg (C false); have := le_abs_self (C true); have := le_abs_self (C false)
      cases τ <;> linarith
    have D0 : 0 ≤ D := by positivity
    have tp : 0 < t := p2.trans_le ht
    refine ⟨1 + D / N + D * t / R, by have : 0 ≤ D / N + D * t / R := by positivity
                                      linarith, fun τ s hs => ?_⟩
    have hs0 := dom s hs
    have sp := h.pos hs0
    have b1 := hD' τ s hs
    have g1 : D ≤ (1 + D / N + D * t / R) * N := by
      have : (1 + D / N + D * t / R) * N = D + (N + D * t / R * N) := by field_simp; ring
      have : 0 ≤ N + D * t / R * N := by positivity
      linarith
    have g2 : D * t ≤ (1 + D / N + D * t / R) * R := by
      have : (1 + D / N + D * t / R) * R = D * t + (R + D / N * R) := by field_simp; ring
      have : 0 ≤ R + D / N * R := by positivity
      linarith
    have ε : W.ε ≤ 1 := (ε_half h).trans (by norm_num)
    have kk := h.K_le hs0
    have u1 : ‖W.K s (part B x y τ s)‖ ≤ D := ((W.K s).le_opNorm _).trans ((mul_le_mul (kk.1.trans ε) b1 (norm_nonneg _) zero_le_one).trans (one_mul D).le)
    have u2 : ‖W.K' s (part B x y τ s)‖ ≤ W.r / s * D := by
      refine ((W.K' s).le_opNorm _).trans (mul_le_mul (kk.2.trans ?_) b1 (norm_nonneg _) (by positivity))
      rw [div_le_div_iff_of_pos_right sp]; exact mul_le_of_le_one_right rp.le ε
    have st := hs.2
    refine ⟨b1.trans g1, u1.trans ?_, u2.trans ?_⟩
    · rw [le_div_iff₀ sp]; exact (mul_le_mul_of_nonneg_left st D0).trans g2
    · rw [le_div_iff₀ (by positivity)]
      calc _ = W.r * (D * s) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left st D0).trans g2) rp.le
  obtain ⟨l, l1', b⟩ := first
  have all : ∀ i : ℕ, Bounds W (part B x y) ((1 + θ ^ i * (l - 1)) * N) ((1 + θ ^ i * (l - 1)) * R) (Set.Icc s₂ t) := fun i => by
    induction i with
    | zero => simpa using b
    | succ i ih =>
      have := step _ (by have : 0 ≤ θ ^ i * (l - 1) := mul_nonneg (pow_nonneg θ0 i) (by linarith)
                         linarith) ih
      rwa [show 1 + θ * (1 + θ ^ i * (l - 1) - 1) = 1 + θ ^ (i + 1) * (l - 1) by rw [pow_succ]; ring] at this
  have lim : Tendsto (fun i : ℕ => 1 + θ ^ i * (l - 1)) atTop (𝓝 1) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one θ0 θ1).mul_const (l - 1)).const_add 1
    simpa using this
  have mem : t ∈ Set.Icc s₂ t := ⟨ht, le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have := lim.mul_const N; rw [one_mul] at this
    exact ge_of_tendsto' this fun i => (all i σ t mem).1
  · have := (lim.mul_const R).div_const t; rw [one_mul] at this
    exact ge_of_tendsto' this fun i => (all i σ t mem).2.1
  · have := ((lim.mul_const R).const_mul W.r).div_const (t ^ 2); rw [one_mul] at this
    exact ge_of_tendsto' this fun i => (all i σ t mem).2.2

#print axioms added
#print axioms each
#print axioms all_waves
#print axioms better
#print axioms settles
end Closes
