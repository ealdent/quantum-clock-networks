import Closes

/- **One time for the matter and for the waves**, for every solution of the whole constraint, for ever, with waves
   of any kind. Seen from Schrödinger's equation, every mean value stops changing, and the error
   has an explicit bound that goes to zero. -/
namespace Lasting
open Filter Topology Complex Bracket Comoving Excited Guests Abides Closes ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

omit [InnerProductSpace ℂ F] in
/-- What changes at most at the rate ρ has a limit, if the sum G of ρ over all later sizes goes to zero. -/
theorem limit_of_tail {φ φ' : ℝ → ℂ} {ρ G : ℝ → ℝ} {s₁ : ℝ} (d : ∀ s, s₁ ≤ s → HasDerivWithinAt φ (φ' s) (Set.Ici s₁) s) (b : ∀ s, s₁ ≤ s → ‖φ' s‖ ≤ ρ s)
    (dG : ∀ s, s₁ ≤ s → HasDerivWithinAt G (-ρ s) (Set.Ici s₁) s) (G0 : ∀ s, s₁ ≤ s → 0 ≤ G s) (lim : Tendsto G atTop (𝓝 0)) :
    ∃ L : ℂ, ∀ s, s₁ ≤ s → ‖φ s - L‖ ≤ G s := by
  have far : ∀ s t, s₁ ≤ s → s ≤ t → ‖φ t - φ s‖ ≤ G s := fun s t hs st => by
    have cφ : ContinuousOn φ (Set.Ici s₁) := fun u hu => (d u hu).continuousWithinAt
    have cG : ContinuousOn G (Set.Ici s₁) := fun u hu => (dG u hu).continuousWithinAt
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun u => φ u - φ s) (f' := φ') (B := fun u => G s - G u) (B' := ρ) (a := s) (b := t)
      ((cφ.mono fun u hu => hs.trans hu.1).sub continuousOn_const)
      (fun u hu => ((d u (hs.trans hu.1)).mono (Set.Ici_subset_Ici.mpr (hs.trans hu.1))).sub_const (φ s)) (by simp)
      (continuousOn_const.sub (cG.mono fun u hu => hs.trans hu.1))
      (fun u hu => (((dG u (hs.trans hu.1)).mono (Set.Ici_subset_Ici.mpr (hs.trans hu.1))).const_sub (G s)).congr_deriv (neg_neg _))
      (fun u hu => b u (hs.trans hu.1)) (Set.right_mem_Icc.mpr st)
    exact this.trans (sub_le_self _ (G0 t (hs.trans st)))
  have out : Tendsto (fun n : ℕ => s₁ + (n : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have cau : CauchySeq fun n : ℕ => φ (s₁ + n) := by
    refine cauchySeq_of_le_tendsto_0 (fun n : ℕ => 2 * G (s₁ + n)) (fun n m N hn hm => ?_) ?_
    · have h0 : s₁ ≤ s₁ + N := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
                                  linarith
      have h1 := far (s₁ + N) (s₁ + n) h0 (by have : (N : ℝ) ≤ n := by exact_mod_cast hn
                                              linarith)
      have h2 := far (s₁ + N) (s₁ + m) h0 (by have : (N : ℝ) ≤ m := by exact_mod_cast hm
                                              linarith)
      rw [dist_eq_norm, show φ (s₁ + n) - φ (s₁ + m) = (φ (s₁ + n) - φ (s₁ + N)) - (φ (s₁ + m) - φ (s₁ + N)) by ring]
      exact (norm_sub_le _ _).trans (by linarith)
    · simpa using (lim.comp out).const_mul 2
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete cau
  refine ⟨L, fun s hs => ?_⟩
  refine le_of_tendsto ((tendsto_const_nhds.sub hL).norm : Tendsto (fun n : ℕ => ‖φ s - φ (s₁ + n)‖) atTop (𝓝 ‖φ s - L‖)) ?_
  filter_upwards [out.eventually_ge_atTop s] with n hn
  rw [norm_sub_rev]; exact far s _ hs hn

variable [CompleteSpace F]

/-- **A quantity that Schrödinger's equation carries along** in the part σ. The number c bounds its size, c g how
    strongly it notices the energies, and T is the sum of g over all later sizes. -/
structure Fits (W : Host F) (σ : Bool) (A : ℝ → F →L[ℂ] F) (c : ℝ) (g T : ℝ → ℝ) : Prop where
  along : Along A W.Q (W.pace σ) W.s₀
  size : ∀ s, W.s₀ ≤ s → ‖A s‖ ≤ c
  once : ∀ s, W.s₀ ≤ s → ‖br (A s) (W.Q s)‖ ≤ c * g s
  twice : ∀ s, W.s₀ ≤ s → ‖br (W.Q s) (br (A s) (W.Q s))‖ ≤ c * g s / s
  tail : ∀ s, W.s₀ ≤ s → HasDerivWithinAt T (-g s) (Set.Ici W.s₀) s
  tail0 : ∀ s, W.s₀ ≤ s → 0 ≤ T s
  g0 : ∀ s, W.s₀ ≤ s → 0 ≤ g s
  dies : Tendsto T atTop (𝓝 0)

/-- The growing part x + i y and the shrinking part x - i y. -/
noncomputable def side (x y : ℝ → F) (σ : Bool) (s : ℝ) : F := x s + ((way σ : ℂ) * I) • y s

variable {W : Host F} {x y : ℝ → F} {s₁ : ℝ} {B B' : ℝ → F →L[ℂ] F}

omit [CompleteSpace F] in
theorem Fits.c0 {σ : Bool} {A : ℝ → F →L[ℂ] F} {c : ℝ} {g T : ℝ → ℝ} (f : Fits W σ A c g T) : 0 ≤ c := (norm_nonneg _).trans (f.size W.s₀ (le_refl _))

/-- From the bounds on the waves to one time, for the parts B x + i y and B x - i y. -/
theorem from_bounds (h : W.Holds) (r : Root W B B') (S : Solves W x y s₁) {N R : ℝ} (N0 : 0 ≤ N) (R0 : 0 ≤ R) (b : Bounds W (part B x y) N R (Set.Ici s₁)) :
    ∃ D, 0 ≤ D ∧ ∀ σ A c g T, Fits W σ A c g T → ∃ L : ℂ, ∀ s, s₁ ≤ s → ‖inner ℂ (part B x y σ s) (A s (part B x y σ s)) - L‖ ≤ D * c * (T s + 1 / s) := by
  have p1 := h.pos S.start; have kp := h.k0; have rp := h.r0; have η0 := heat0 W
  set w := 1 / s₁ with hw
  have w0 : 0 < w := by positivity
  set Φ := fromR W w * R + fromN W w * N with hΦ
  have Φ0 : 0 ≤ Φ := by obtain ⟨_, _⟩ := from0 h w0.le; positivity
  set D := 2 * Φ * N + W.k * N * (R + heat W * w * N + 1 / 2 * N) with hD
  have D0 : 0 ≤ D := by positivity
  refine ⟨D, D0, fun σ A c g T f => ?_⟩
  have c0 := f.c0
  have mv := moves r S σ
  refine limit_of_tail (ρ := fun s => D * c * (g s + 1 / s ^ 2)) (G := fun s => D * c * (T s + 1 / s)) (fun s hs => mean_rate mv (f.along.later S.start) hs) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) ?_
  · have hs0 := S.start.trans hs
    have sp := h.pos hs0
    have ws : 1 / s ≤ w := one_div_le_one_div_of_le p1 hs
    have g0 := f.g0 s hs0
    obtain ⟨b1, b2, b3⟩ := b σ s hs
    have hf := added h r S.start hs N0 (fun τ s' hs' => by rw [Set.mem_singleton_iff.mp hs']; exact b τ s hs)
    rw [← hw, ← hΦ] at hf
    have hq := (Q_on h hs0 b1 b2 b3).1
    have pa : |W.pace σ s| = W.k * s := by rw [Host.pace, abs_mul, way_abs, one_mul, abs_of_pos (by positivity)]
    have hA : ∀ v : F, ‖A s v‖ ≤ c * ‖v‖ := fun v => ((A s).le_opNorm v).trans (mul_le_mul_of_nonneg_right (f.size s hs0) (norm_nonneg v))
    have r1 : ‖rest A B W.Q (W.pace σ) (part B x y σ) s‖ ≤ W.k * c * (R + heat W * w * N + 1 / 2 * N) * g s := by
      calc _ ≤ |W.pace σ s| * (‖br (A s) (W.Q s)‖ * ‖W.Q s (part B x y σ s)‖ + 1 / 2 * ‖br (W.Q s) (br (A s) (W.Q s))‖ * ‖part B x y σ s‖) := rest_le mv hs
        _ ≤ W.k * s * (c * g s * ((R + heat W * (1 / s) * N) / s) + 1 / 2 * (c * g s / s) * N) := by
          rw [pa]
          refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul (f.once s hs0) hq (norm_nonneg _) (by positivity)) ?_) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (f.twice s hs0) (by norm_num)) b1 (norm_nonneg _) (by positivity)
        _ ≤ W.k * s * (c * g s * ((R + heat W * w * N) / s) + 1 / 2 * (c * g s / s) * N) := by gcongr
        _ = _ := by field_simp
    have t1 : ‖inner ℂ (B' s (x s)) (A s (part B x y σ s))‖ ≤ Φ / s ^ 2 * (c * N) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul hf ((hA _).trans (mul_le_mul_of_nonneg_left b1 c0)) (norm_nonneg _) (by positivity))
    have t2 : ‖inner ℂ (part B x y σ s) (rest A B W.Q (W.pace σ) (part B x y σ) s + A s (B' s (x s)))‖ ≤ N * (W.k * c * (R + heat W * w * N + 1 / 2 * N) * g s + c * (Φ / s ^ 2)) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul b1 ((norm_add_le _ _).trans (add_le_add r1 ((hA _).trans (mul_le_mul_of_nonneg_left hf c0)))) (norm_nonneg _) N0)
    calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add t1 t2)
      _ = c * (2 * Φ * N * (1 / s ^ 2) + W.k * N * (R + heat W * w * N + 1 / 2 * N) * g s) := by ring
      _ ≤ c * (2 * Φ * N * (g s + 1 / s ^ 2) + W.k * N * (R + heat W * w * N + 1 / 2 * N) * (g s + 1 / s ^ 2)) := by
        have : 0 ≤ 1 / s ^ 2 := by positivity
        gcongr <;> linarith
      _ = _ := by rw [hD]; ring
  · have hs0 := S.start.trans hs
    have d2 := (hasDerivAt_inv (h.pos hs0).ne').hasDerivWithinAt (s := Set.Ici s₁)
    have := (((f.tail s hs0).mono (Set.Ici_subset_Ici.mpr S.start)).fun_add d2).const_mul (D * c)
    simp only [one_div]
    exact this.congr_deriv (by ring)
  · have hs0 := S.start.trans hs
    have := f.tail0 s hs0; have := h.pos hs0
    positivity
  · have h1 : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := by simpa only [one_div] using tendsto_inv_atTop_zero
    simpa using (f.dies.add h1).const_mul (D * c)

/-- **One time for ever, for waves of any kind.** Let waves come in for ever, let them be quiet when they come in,
    and let their coupling be below one. Then for every solution there is a size s₂ and a number D with this:
    the energy of all waves on the state is at most D/s, wave j leaves its quiet state by at most D/S j at all later
    sizes, and every quantity A that Schrödinger's equation carries along has a mean that goes to a limit, in
    the growing part x + i y and in the shrinking part x - i y. The numbers s₂ and D do not depend on A. -/
theorem one_time (h : W.Holds) (c : coupling W < 1) (S : Solves W x y s₁) {o : ℕ} (still : Still W x y s₁ o) :
    ∃ s₂, s₁ ≤ s₂ ∧ ∃ D, 0 ≤ D ∧ (∀ σ s, s₂ ≤ s → ‖side x y σ s‖ ≤ D ∧ ‖W.K s (side x y σ s)‖ ≤ D / s) ∧ (∀ σ j s, s₂ ≤ s → ‖W.q σ j s (side x y σ s)‖ ≤ D / W.S j) ∧
      ∀ σ A c g T, Fits W σ A c g T → ∃ L : ℂ, ∀ s, s₂ ≤ s → ‖inner ℂ (side x y σ s) (A s (side x y σ s)) - L‖ ≤ D * c * (T s + 1 / s) := by
  obtain ⟨B, B', r⟩ := h.has_root
  obtain ⟨s₂, l, still₂, N, R, N0, R0, b⟩ := settles h c r S still
  have S₂ := S.later l
  obtain ⟨D, D0, hD⟩ := from_bounds h r S₂ N0 R0 b
  have p2 := h.pos S₂.start; have h0 := heat0 W; have kp := h.k0; have κ0 := h.κ0; have η0 := h.η0
  set E := 2 * (R + heat W * (1 / s₂) * N) with hE
  have E0 : 0 ≤ E := by positivity
  -- the two ways to write the parts are close to each other
  have near : ∀ σ s, s₂ ≤ s → ‖side x y σ s - part B x y σ s‖ ≤ E / s := fun σ s hs => by
    have hs0 := S₂.start.trans hs
    have sp := h.pos hs0
    obtain ⟨_, sq, nb, _, _⟩ := r s hs0
    have e : side x y σ s - part B x y σ s = -((B s - 1) (x s)) := by
      unfold side part; rw [sub_apply, one_apply]; abel
    have h1 : ‖W.Q s (x s)‖ ≤ 2 * ‖W.Q s (B s (x s))‖ := by
      have k : W.Q s = B s * B s - 1 := by rw [sq]; abel
      have c : W.Q s (B s (x s)) = B s (W.Q s (x s)) := by
        change (W.Q s * B s) (x s) = (B s * W.Q s) (x s); congr 1; rw [k]; noncomm_ring
      have e : W.Q s (x s) = W.Q s (B s (x s)) - (B s - 1) (W.Q s (x s)) := by rw [c]; simp
      have h2 := norm_sub_le (W.Q s (B s (x s))) ((B s - 1) (W.Q s (x s)))
      have h3 := ((B s - 1).le_opNorm (W.Q s (x s))).trans (mul_le_mul_of_nonneg_right nb (norm_nonneg _))
      rw [← e] at h2; linarith
    have q := fun σ => (Q_on h hs0 (b σ s hs).1 (b σ s hs).2.1 (b σ s hs).2.2).1
    have h2 : ‖W.Q s (B s (x s))‖ ≤ (R + heat W * (1 / s) * N) / s := by
      rw [both B x y s, map_smul, map_add, norm_smul]
      have h1 := norm_add_le (W.Q s (part B x y true s)) (W.Q s (part B x y false s))
      have h2 := q true
      have h3 := q false
      norm_num at h1 h2 h3 ⊢; linarith
    have ws : 1 / s ≤ 1 / s₂ := one_div_le_one_div_of_le p2 hs
    have h3 : (R + heat W * (1 / s) * N) / s ≤ (R + heat W * (1 / s₂) * N) / s := by gcongr
    rw [e, norm_neg]
    calc _ ≤ ‖W.Q s (x s)‖ := Bracket.on_state nb sq (x s)
      _ ≤ 2 * ((R + heat W * (1 / s₂) * N) / s) := by linarith
      _ = _ := by rw [hE]; ring
  set M := E / s₂ + 2 * N with hM
  have M0 : 0 ≤ M := by positivity
  set A₀ := leaves W N R (1 / s₂) with hA₀
  have A0 : 0 ≤ A₀ := by
    obtain ⟨_, _⟩ := from0 h (u := 1 / s₂) (by positivity)
    rw [hA₀]; unfold leaves; positivity
  have EM : 0 ≤ E * M := by positivity
  have most : ∀ σ s, s₂ ≤ s → ‖side x y σ s‖ + ‖part B x y σ s‖ ≤ M := fun σ s hs => by
    have h1 : ‖side x y σ s‖ ≤ ‖side x y σ s - part B x y σ s‖ + ‖part B x y σ s‖ := by simpa using norm_add_le (side x y σ s - part B x y σ s) (part B x y σ s)
    have h2 : E / s ≤ E / s₂ := by gcongr
    have h3 := (b σ s hs).1
    have h4 := near σ s hs
    linarith
  refine ⟨s₂, l, (M + (R + E) + (A₀ + E)) + (D + E * M), by positivity, fun σ s hs => ⟨?_, ?_⟩, fun σ j s hs => ?_, fun σ A c g T f => ?_⟩
  · have := most σ s hs; have := norm_nonneg (part B x y σ s); linarith
  · have hs0 := S₂.start.trans hs
    have sp := h.pos hs0
    have kk : ‖W.K s‖ ≤ 1 := (h.K_le hs0).1.trans ((ε_half h).trans (by norm_num))
    have e : W.K s (side x y σ s) = W.K s (part B x y σ s) + W.K s (side x y σ s - part B x y σ s) := by rw [← map_add]; congr 1; abel
    have h1 := (b σ s hs).2.1
    have h2 := ((W.K s).le_opNorm (side x y σ s - part B x y σ s)).trans ((mul_le_mul kk (near σ s hs) (norm_nonneg _) zero_le_one).trans (one_mul _).le)
    rw [e]
    calc _ ≤ R / s + E / s := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = (R + E) / s := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) sp.le
  · have hs0 := S₂.start.trans hs
    have sp := h.pos hs0; have Sp := h.Spos j
    rcases le_or_gt (W.S j) s with c | c
    · have h1 := each h r S₂ still₂ R0 hs (fun τ u hu => b τ u hu.1) σ c
      have h2 := ((h.asks σ j s hs0).on (side x y σ s - part B x y σ s)).trans (near σ s hs)
      have h3 : E / s ≤ E / W.S j := by gcongr
      have e : W.q σ j s (side x y σ s) = W.q σ j s (part B x y σ s) + W.q σ j s (side x y σ s - part B x y σ s) := by rw [← map_add]; congr 1; abel
      rw [e]
      calc _ ≤ A₀ / W.S j + E / W.S j := (norm_add_le _ _).trans (add_le_add h1 (h2.trans h3))
        _ = (A₀ + E) / W.S j := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) Sp.le
    · obtain ⟨z1, z2⟩ := stays h S₂ hs c.le (hs.trans_lt c) (still₂ σ j (hs.trans_lt c))
      rw [side, map_add, map_smul, z1, z2, smul_zero, add_zero, norm_zero]; positivity
  · have c0 := f.c0
    obtain ⟨L, hL⟩ := hD σ A c g T f
    refine ⟨L, fun s hs => ?_⟩
    have hs0 := S₂.start.trans hs
    have sp := h.pos hs0
    have T0 := f.tail0 s hs0
    set v := side x y σ s with hv
    set a := part B x y σ s with ha
    have n1 := near σ s hs
    have n2 := most σ s hs
    have hA : ∀ v : F, ‖A s v‖ ≤ c * ‖v‖ := fun v => ((A s).le_opNorm v).trans (mul_le_mul_of_nonneg_right (f.size s hs0) (norm_nonneg v))
    have e : inner ℂ v (A s v) - L = (inner ℂ a (A s a) - L) + (inner ℂ (v - a) (A s v) + inner ℂ a (A s (v - a))) := by
      rw [map_sub, inner_sub_left, inner_sub_right]; ring
    have h1 : ‖inner ℂ (v - a) (A s v)‖ ≤ E / s * (c * ‖v‖) := (norm_inner_le_norm _ _).trans (mul_le_mul n1 (hA v) (norm_nonneg _) (by positivity))
    have h2 : ‖inner ℂ a (A s (v - a))‖ ≤ ‖a‖ * (c * (E / s)) := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((hA _).trans (mul_le_mul_of_nonneg_left n1 c0)) (norm_nonneg _))
    rw [e]
    calc _ ≤ D * c * (T s + 1 / s) + (E / s * (c * ‖v‖) + ‖a‖ * (c * (E / s))) := (norm_add_le _ _).trans (add_le_add (hL s hs) ((norm_add_le _ _).trans (add_le_add h1 h2)))
      _ = D * c * (T s + 1 / s) + E * c * (1 / s) * (‖v‖ + ‖a‖) := by ring
      _ ≤ D * c * (T s + 1 / s) + E * c * (1 / s) * M := by gcongr
      _ ≤ D * c * (T s + 1 / s) + E * c * (T s + 1 / s) * M := by gcongr; linarith
      _ = (D + E * M) * c * (T s + 1 / s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) c0) (by positivity)

/-- **What belongs to the matter and to the first m waves** is such a quantity. -/
theorem of_matter_and_waves (h : W.Holds) {σ : Bool} {A : ℝ → F →L[ℂ] F} {c : ℝ} (m : ℕ) (a : Along A W.Q (W.pace σ) W.s₀) (size : ∀ s, W.s₀ ≤ s → ‖A s‖ ≤ c)
    (other : ∀ j s, W.s₀ ≤ s → m ≤ j → Commute (A s) (W.w j s)) :
    ∃ Λ, 0 ≤ Λ ∧ Fits W σ A c (fun s => Λ * (∑ j ∈ Finset.range m, W.c j s + heat W * (1 / s ^ 2))) (fun s => Λ * (∑ j ∈ Finset.range m, W.T j s + heat W * s⁻¹)) := by
  have h0 := heat0 W; have κ0 := h.κ0; have p0 := h.s0; have kp := h.k0
  have c0 : 0 ≤ c := (norm_nonneg _).trans (size W.s₀ le_rfl)
  set g : ℝ → ℝ := fun s => ∑ j ∈ Finset.range m, W.c j s + heat W * (1 / s ^ 2) with hg
  have g0 : ∀ s, W.s₀ ≤ s → 0 ≤ g s := fun s hs => add_nonneg (Finset.sum_nonneg fun j _ => h.c0 j hs) (by have := h.pos hs; positivity)
  set Λ₀ := m * W.κ + heat W * (1 / W.s₀) with hΛ
  have Λ0 : 0 ≤ Λ₀ := by positivity
  have sg : ∀ s, W.s₀ ≤ s → s * g s ≤ Λ₀ := fun s hs => by
    have sp := h.pos hs
    have e : s * g s = ∑ j ∈ Finset.range m, s * W.c j s + heat W * (1 / s) := by rw [hg]; simp only; rw [mul_add, Finset.mul_sum]; congr 1; field_simp
    have h1 : ∑ j ∈ Finset.range m, s * W.c j s ≤ m * W.κ := by
      refine (Finset.sum_le_sum fun j _ => h.turn j s hs).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [e, hΛ]; gcongr
  -- the energy that A notices
  set P : ℝ → F →L[ℂ] F := fun s => ∑ j ∈ Finset.range m, W.w j s + ((1 / (W.k * s) ^ 2 : ℝ) : ℂ) • W.H with hP
  have nP : ∀ s, W.s₀ ≤ s → ‖P s‖ ≤ g s := fun s hs => by
    have sp := h.pos hs
    refine (norm_add_le _ _).trans (add_le_add (norm_sum_le_of_le _ fun j _ => h.size j s hs) (le_of_eq ?_))
    rw [norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]; unfold heat; field_simp
  have sees : ∀ s, W.s₀ ≤ s → ∀ X : F →L[ℂ] F, (∀ j, m ≤ j → Commute X (W.w j s)) → br X (W.Q s) = br X (P s) := fun s hs X hX => by
    have e : W.Q s = P s + ∑ j ∈ Finset.Ico m (max m (W.count s)), W.w j s := by
      rw [Host.Q, (h.K_is hs (le_max_right m (W.count s))).1, ← Finset.sum_range_add_sum_Ico _ (le_max_left m (W.count s))]; simp only [hP]; abel
    have z : br X (∑ j ∈ Finset.Ico m (max m (W.count s)), W.w j s) = 0 := Rooted.br_zero.mpr (Commute.sum_right _ _ _ fun j hj => hX j (Finset.mem_Ico.mp hj).1)
    calc _ = br X (P s) + br X (∑ j ∈ Finset.Ico m (max m (W.count s)), W.w j s) := by rw [e]; unfold br; noncomm_ring
      _ = _ := by rw [z, add_zero]
  have own : ∀ s, W.s₀ ≤ s → ∀ j, m ≤ j → Commute (P s) (W.w j s) := fun s hs j hj =>
    (Commute.sum_left _ _ _ fun i hi => h.ww i j (by have := Finset.mem_range.mp hi; omega) s s hs hs).add_left ((h.Hw j s hs).smul_left _)
  have b1 : ∀ s, W.s₀ ≤ s → ‖br (A s) (P s)‖ ≤ 2 * c * g s := fun s hs => by
    have := g0 s hs
    exact (Throng.br_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (size s hs) (by norm_num)) (nP s hs) (norm_nonneg _) (by positivity))
  refine ⟨2 + 4 * Λ₀, by positivity, a, size, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, ?_⟩
  · have := g0 s hs
    rw [sees s hs (A s) fun j hj => other j s hs hj]
    refine (b1 s hs).trans ?_
    have : 0 ≤ c * (4 * Λ₀ * g s) := by positivity
    calc _ ≤ 2 * c * g s + c * (4 * Λ₀ * g s) := by linarith
      _ = _ := by ring
  · have gs := g0 s hs
    have sp := h.pos hs
    have cb : ∀ j, m ≤ j → Commute (br (A s) (P s)) (W.w j s) := fun j hj =>
      ((other j s hs hj).mul_left (own s hs j hj)).sub_left ((own s hs j hj).mul_left (other j s hs hj))
    rw [sees s hs (A s) fun j hj => other j s hs hj]
    have flip : br (W.Q s) (br (A s) (P s)) = -br (br (A s) (P s)) (P s) := by rw [← sees s hs _ cb]; unfold br; noncomm_ring
    rw [flip, norm_neg, le_div_iff₀ sp]
    calc _ ≤ 2 * (2 * c * g s) * g s * s := by
          refine mul_le_mul_of_nonneg_right ((Throng.br_le _ _).trans ?_) sp.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left (b1 s hs) (by norm_num)) (nP s hs) (norm_nonneg _) (by positivity)
      _ = 4 * c * g s * (s * g s) := by ring
      _ ≤ 4 * c * g s * Λ₀ := mul_le_mul_of_nonneg_left (sg s hs) (by positivity)
      _ ≤ 4 * c * g s * Λ₀ + 2 * c * g s := le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  · have d1 := HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.range m) => h.tail j s hs
    have d2 := ((hasDerivAt_inv (h.pos hs).ne').hasDerivWithinAt (s := Set.Ici W.s₀)).const_mul (heat W)
    refine ((d1.fun_add d2).const_mul (2 + 4 * Λ₀)).congr_deriv ?_
    rw [Finset.sum_neg_distrib]; ring
  · have := h.pos hs
    have : 0 ≤ ∑ j ∈ Finset.range m, W.T j s := Finset.sum_nonneg fun j _ => h.tail0 j s hs
    positivity
  · have := g0 s hs; positivity
  · have d1 : Tendsto (fun s => ∑ j ∈ Finset.range m, W.T j s) atTop (𝓝 0) := by simpa using tendsto_finset_sum (Finset.range m) fun j _ => h.dies j
    simpa using (d1.add (tendsto_inv_atTop_zero.const_mul (heat W))).const_mul (2 + 4 * Λ₀)

#print axioms limit_of_tail
#print axioms from_bounds
#print axioms one_time
#print axioms of_matter_and_waves
end Lasting
