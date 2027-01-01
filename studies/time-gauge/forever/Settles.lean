import Sums

/- **The energy of all waves dies out like 1/s**, for every solution of the whole constraint, while new
   waves come in for ever. The bounds of the last file improve each other, and what is left in the
   end does not depend on how far one looks. -/
namespace Settles
open Filter Topology Complex Bracket Comoving Onward Holding Sums

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **How strongly the waves act back on themselves.** The first term is the energy of a wave in units of
    the pace, times that of all waves. In both factors only what leaves the quiet state counts, in at
    least one of them. The second term is the energy of all waves in another count. -/
noncomputable def coupling (W : Sky F) : ℝ := 2 * W.k * (W.e₁ * W.ε₁ + W.e₁ * W.ε₂ + W.e₂ * W.ε₁) + 6 * W.r * W.ν * (2 * W.e₁ + W.e₂)

noncomputable def inner₁ (W : Sky F) (w Y : ℝ) : ℝ := W.k * Y * (1 + 4 * W.r * (heat W + (2 * W.e₁ + W.e₂)) * w ^ 2) + (W.ν + w ^ 2) * (fromR W w + 4 * W.r * w * fromN W w + 4 * W.r)
noncomputable def factor₁ (W : Sky F) (w : ℝ) : ℝ := 2 * W.e₁ * inner₁ W w (W.ε₁ + W.ε₂) + W.e₂ * inner₁ W w (2 * W.ε₁) + Real.sqrt (W.ε₁ * W.e₁) * (4 * W.r * w)
noncomputable def factor₂ (W : Sky F) (w : ℝ) : ℝ := fromR W w / (4 * W.r) + w * fromN W w

theorem collects_is (W : Sky F) {w : ℝ} (w0 : w ≠ 0) (r0 : W.r ≠ 0) (N Y : ℝ) : collects W N (N / (4 * W.r * w)) w Y = N / (4 * W.r * w) * inner₁ W w Y := by
  unfold collects inner₁; field_simp; ring

theorem next₁ (W : Sky F) {w : ℝ} (w0 : w ≠ 0) (r0 : W.r ≠ 0) (N : ℝ) : nextR W N (N / (4 * W.r * w)) w = N / (4 * W.r * w) * factor₁ W w := by
  unfold nextR factor₁; rw [collects_is W w0 r0, collects_is W w0 r0]; field_simp

theorem next₂ (W : Sky F) {w : ℝ} (w0 : w ≠ 0) (r0 : W.r ≠ 0) (N : ℝ) : w * (fromR W w * (N / (4 * W.r * w)) + fromN W w * N) = N * factor₂ W w := by
  unfold factor₂; field_simp

/-- If the coupling is below one, the bounds improve each other from some size on. -/
theorem late_enough (W : Sky F) (r0 : 0 < W.r) (c : coupling W < 1) : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∃ w₀ > 0, ∀ w, 0 < w → w ≤ w₀ → factor₁ W w ≤ θ ∧ factor₂ W w ≤ θ := by
  obtain ⟨θ, h1, h2⟩ := exists_between (max_lt c (by norm_num : (1 / 2 : ℝ) < 1))
  have c1 : Continuous (factor₁ W) := by unfold factor₁ inner₁ fromR fromN; fun_prop
  have c2 : Continuous (factor₂ W) := by unfold factor₂ fromR fromN; fun_prop
  have v1 : factor₁ W 0 = coupling W := by unfold factor₁ inner₁ fromR coupling; ring
  have v2 : factor₂ W 0 = 1 / 2 := by unfold factor₂ fromR; field_simp; ring
  have e1 : ∀ᶠ w in 𝓝 (0 : ℝ), factor₁ W w < θ := (c1.tendsto 0).eventually_lt_const (by rw [v1]; exact (le_max_left _ _).trans_lt h1)
  have e2 : ∀ᶠ w in 𝓝 (0 : ℝ), factor₂ W w < θ := (c2.tendsto 0).eventually_lt_const (by rw [v2]; exact (le_max_right _ _).trans_lt h1)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.mp (e1.and e2)
  refine ⟨θ, le_trans (by norm_num) ((le_max_right _ _).trans h1.le), h2, ε / 2, by positivity, fun w w0 wε => ?_⟩
  have := hε (y := w) (by rw [Real.dist_eq, sub_zero, abs_of_pos w0]; linarith)
  exact ⟨this.1.le, this.2.le⟩

variable [CompleteSpace F] {W : Sky F} {x y : ℝ → F} {s₁ : ℝ} {B B' : ℝ → F →L[ℂ] F}

theorem mono (h : W.Holds) {a : Bool → ℝ → F} {N N' R R' : ℝ} {D : Set ℝ} (hD : ∀ s ∈ D, W.s₀ ≤ s) (b : Bounds W a N R D) (hN : N ≤ N') (hR : R ≤ R') : Bounds W a N' R' D := fun σ s hs => by
  obtain ⟨b1, b2, b3⟩ := b σ s hs
  have sp := h.pos (hD s hs); have rp := h.r0
  exact ⟨b1.trans hN, b2.trans (by gcongr), b3.trans (by gcongr)⟩

/-- **The bounds close.** From some size s₂ on, both parts stay bounded, and the energy of all waves on them
    is at most R/s, for ever. At the start all waves from some number on are quiet, and all others may be
    in any state together with the matter. -/
theorem settles (h : W.Holds) (c : coupling W < 1) (r : Root W B B') (S : Solves W x y s₁) {o : ℝ} (still : Still W x y s₁ o) :
    ∃ s₂, s₁ ≤ s₂ ∧ Still W x y s₂ (W.ν * s₂ ^ 2) ∧ ∃ N R, 0 ≤ N ∧ 0 ≤ R ∧ Bounds W (part B x y) N R (Set.Ici s₂) := by
  have νp := h.ν0; have rp := h.r0
  obtain ⟨θ, θ0, θ1, w₀, w₀p, hw⟩ := late_enough W rp c
  set s₂ := max s₁ (max (1 / w₀) (max 1 (o / W.ν))) with hs₂
  have l1 : s₁ ≤ s₂ := le_max_left _ _
  have l2 : 1 / w₀ ≤ s₂ := (le_max_left _ _).trans (le_max_right _ _)
  have l3 : 1 ≤ s₂ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have l4 : o / W.ν ≤ s₂ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have S₂ := S.later l1
  have p2 := h.pos S₂.start
  have many : o ≤ W.ν * s₂ ^ 2 := by
    rw [div_le_iff₀ νp] at l4
    nlinarith [mul_nonneg νp.le (mul_nonneg p2.le (sub_nonneg.mpr l3))]
  have still₂ : Still W x y s₂ (W.ν * s₂ ^ 2) := fun σ j l => stays h S l1 l (still σ j (many.trans l))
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
    have ε : 2 * W.ε₁ + W.ε₂ ≤ 1 := by
      have := h.small
      have : 0 ≤ 1 / (W.k * W.s₀) ^ 2 * ‖W.H‖ := by positivity
      linarith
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

#print axioms late_enough
#print axioms settles
end Settles
