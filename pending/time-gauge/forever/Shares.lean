import Settles
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/- **One time for the matter and for the waves**, for every solution of the whole constraint, while new
   waves come in for ever. Seen from Schrödinger's equation, every mean value stops
   changing, and the error is at most a constant over the root of the volume. -/
namespace Shares
open Filter Topology Complex Bracket Comoving Pairs Throng Onward Holding Sums Settles ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

omit [InnerProductSpace ℂ F] in
/-- What changes at most at the rate D/s² has a limit, and is D/s away from it. -/
theorem limit_of_rate {φ φ' : ℝ → ℂ} {D s₁ : ℝ} (p : 0 < s₁) (d : ∀ s, s₁ ≤ s → HasDerivWithinAt φ (φ' s) (Set.Ici s₁) s) (b : ∀ s, s₁ ≤ s → ‖φ' s‖ ≤ D / s ^ 2) :
    ∃ L : ℂ, ∀ s, s₁ ≤ s → ‖φ s - L‖ ≤ D / s := by
  have D0 : 0 ≤ D := by
    have := mul_nonneg ((norm_nonneg _).trans (b s₁ le_rfl)) (sq_nonneg s₁)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have far : ∀ s t, s₁ ≤ s → s ≤ t → ‖φ t - φ s‖ ≤ D / s := fun s t hs st => by
    have sp := p.trans_le hs
    have tp := sp.trans_le st
    have cφ : ContinuousOn φ (Set.Ici s₁) := fun u hu => (d u hu).continuousWithinAt
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun u => φ u - φ s) (f' := φ') (B := fun u => D * s⁻¹ - D * u⁻¹) (B' := fun u => D / u ^ 2) (a := s) (b := t)
      ((cφ.mono fun u hu => hs.trans hu.1).sub continuousOn_const)
      (fun u hu => ((d u (hs.trans hu.1)).mono (Set.Ici_subset_Ici.mpr (hs.trans hu.1))).sub_const (φ s)) (by simp)
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_inv₀.mono fun u hu => (sp.trans_le hu.1).ne')))
      (fun u hu => by
        have := ((hasDerivAt_inv (sp.trans_le hu.1).ne').const_mul D).const_sub (D * s⁻¹)
        exact (this.congr_deriv (by ring)).hasDerivWithinAt)
      (fun u hu => b u (hs.trans hu.1)) (Set.right_mem_Icc.mpr st)
    refine this.trans ?_
    have : 0 ≤ D * t⁻¹ := by positivity
    rw [div_eq_mul_inv]; linarith
  have cau : CauchySeq fun n : ℕ => φ (s₁ + n) := by
    refine cauchySeq_of_le_tendsto_0 (fun n : ℕ => 2 * (D / (s₁ + n))) (fun n m N hn hm => ?_) ?_
    · have h0 : s₁ ≤ s₁ + N := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
                                  linarith
      have h1 := far (s₁ + N) (s₁ + n) h0 (by have : (N : ℝ) ≤ n := by exact_mod_cast hn
                                              linarith)
      have h2 := far (s₁ + N) (s₁ + m) h0 (by have : (N : ℝ) ≤ m := by exact_mod_cast hm
                                              linarith)
      rw [dist_eq_norm, show φ (s₁ + n) - φ (s₁ + m) = (φ (s₁ + n) - φ (s₁ + N)) - (φ (s₁ + m) - φ (s₁ + N)) by ring]
      exact (norm_sub_le _ _).trans (by linarith)
    · have h1 : Tendsto (fun n : ℕ => s₁ + (n : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
      simpa using (h1.const_div_atTop D).const_mul 2
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete cau
  refine ⟨L, fun s hs => ?_⟩
  have h1 : Tendsto (fun n : ℕ => ‖φ s - φ (s₁ + n)‖) atTop (𝓝 ‖φ s - L‖) := (tendsto_const_nhds.sub hL).norm
  refine le_of_tendsto h1 ?_
  filter_upwards [(tendsto_atTop_add_const_left _ s₁ tendsto_natCast_atTop_atTop).eventually_ge_atTop s] with n hn
  rw [norm_sub_rev]; exact far s _ hs hn

variable [CompleteSpace F]

/-- **A quantity that Schrödinger's equation carries along** in the part σ, and that notices only a
    limited part of the energies. The number c bounds its size and how strongly it notices them. -/
structure Fits (W : Sky F) (σ : Bool) (A : ℝ → F →L[ℂ] F) (c : ℝ) : Prop where
  along : Along A W.Q (W.pace σ) W.s₀
  size : ∀ s, W.s₀ ≤ s → ‖A s‖ ≤ c
  once : ∀ s, W.s₀ ≤ s → ‖br (A s) (W.Q s)‖ ≤ c / s ^ 2
  twice : ∀ s, W.s₀ ≤ s → ‖br (W.Q s) (br (A s) (W.Q s))‖ ≤ c / s ^ 3

/-- The growing part x + i y and the shrinking part x - i y. -/
noncomputable def side (x y : ℝ → F) (σ : Bool) (s : ℝ) : F := x s + ((sign σ : ℂ) * I) • y s

variable {W : Sky F} {x y : ℝ → F} {s₁ : ℝ} {B B' : ℝ → F →L[ℂ] F}

theorem Fits.c0 {σ : Bool} {A : ℝ → F →L[ℂ] F} {c : ℝ} (f : Fits W σ A c) : 0 ≤ c := (norm_nonneg _).trans (f.size W.s₀ (le_refl _))

/-- From the bounds on the waves to one time, for the parts B x + i y and B x - i y. -/
theorem from_bounds (h : W.Holds) (r : Root W B B') (S : Solves W x y s₁) {N R : ℝ} (N0 : 0 ≤ N) (R0 : 0 ≤ R) (b : Bounds W (part B x y) N R (Set.Ici s₁)) :
    ∃ D, 0 ≤ D ∧ ∀ σ A c, Fits W σ A c → ∃ L : ℂ, ∀ s, s₁ ≤ s → ‖inner ℂ (part B x y σ s) (A s (part B x y σ s)) - L‖ ≤ D * c / s := by
  have p1 := h.pos S.start; have kp := h.k0; have rp := h.r0; have η0 := heat0 W
  set w := 1 / s₁ with hw
  have w0 : 0 < w := by positivity
  set Φ := fromR W w * R + fromN W w * N with hΦ
  have Φ0 : 0 ≤ Φ := by
    have : 0 ≤ fromR W w := by unfold fromR; positivity
    have : 0 ≤ fromN W w := by unfold fromN; positivity
    positivity
  refine ⟨2 * Φ * N + W.k * N * (R + heat W * w * N + 1 / 2 * N), by positivity, fun σ A c f => ?_⟩
  have c0 := f.c0
  have mv := moves r S σ
  refine limit_of_rate p1 (fun s hs => mean_rate mv (f.along.later S.start) hs) fun s hs => ?_
  have hs0 := S.start.trans hs
  have sp := h.pos hs0
  have ws : 1 / s ≤ w := one_div_le_one_div_of_le p1 hs
  obtain ⟨b1, b2, b3⟩ := b σ s hs
  have hf := added h r S.start hs N0 (fun τ s' hs' => by rw [Set.mem_singleton_iff.mp hs']; exact b τ s hs)
  rw [← hw, ← hΦ] at hf
  have hq := (Q_on h hs0 b1 b2 b3).1
  have pa : |W.pace σ s| = W.k * s := by rw [Sky.pace, abs_mul, sign_abs, one_mul, abs_of_pos (by positivity)]
  have hA : ∀ v : F, ‖A s v‖ ≤ c * ‖v‖ := fun v => ((A s).le_opNorm v).trans (mul_le_mul_of_nonneg_right (f.size s hs0) (norm_nonneg v))
  have r1 : ‖rest A B W.Q (W.pace σ) (part B x y σ) s‖ ≤ W.k * c * (R + heat W * w * N + 1 / 2 * N) / s ^ 2 := by
    calc _ ≤ |W.pace σ s| * (‖br (A s) (W.Q s)‖ * ‖W.Q s (part B x y σ s)‖ + 1 / 2 * ‖br (W.Q s) (br (A s) (W.Q s))‖ * ‖part B x y σ s‖) := rest_le mv hs
      _ ≤ W.k * s * (c / s ^ 2 * ((R + heat W * (1 / s) * N) / s) + 1 / 2 * (c / s ^ 3) * N) := by
        rw [pa]
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul (f.once s hs0) hq (norm_nonneg _) (by positivity)) ?_) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (f.twice s hs0) (by norm_num)) b1 (norm_nonneg _) (by positivity)
      _ ≤ W.k * s * (c / s ^ 2 * ((R + heat W * w * N) / s) + 1 / 2 * (c / s ^ 3) * N) := by gcongr
      _ = _ := by field_simp
  have t1 : ‖inner ℂ (B' s (x s)) (A s (part B x y σ s))‖ ≤ Φ / s ^ 2 * (c * N) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hf ((hA _).trans (mul_le_mul_of_nonneg_left b1 c0)) (norm_nonneg _) (by positivity))
  have t2 : ‖inner ℂ (part B x y σ s) (rest A B W.Q (W.pace σ) (part B x y σ) s + A s (B' s (x s)))‖ ≤ N * (W.k * c * (R + heat W * w * N + 1 / 2 * N) / s ^ 2 + c * (Φ / s ^ 2)) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul b1 ((norm_add_le _ _).trans (add_le_add r1 ((hA _).trans (mul_le_mul_of_nonneg_left hf c0)))) (norm_nonneg _) N0)
  calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add t1 t2)
    _ = _ := by ring

/-- **One time for ever.** Let waves come in for ever, at a fixed shortest wavelength or at any other, let them
    be quiet when they come in, and let their coupling be below one. Then for every solution there is a
    size s₂ and a number D, so that for every quantity A that Schrödinger's equation
    carries along, its mean in the growing part x + i y, and in the shrinking part x - i y, has a
    limit and is at most D c/s away from it. The numbers s₂ and D do not depend on A. -/
theorem one_time (h : W.Holds) (c : coupling W < 1) (S : Solves W x y s₁) {o : ℝ} (still : Still W x y s₁ o) :
    ∃ s₂, s₁ ≤ s₂ ∧ ∃ D, 0 ≤ D ∧ (∀ σ s, s₂ ≤ s → ‖W.K s (side x y σ s)‖ ≤ D / s) ∧
      ∀ σ A c, Fits W σ A c → ∃ L : ℂ, ∀ s, s₂ ≤ s → ‖inner ℂ (side x y σ s) (A s (side x y σ s)) - L‖ ≤ D * c / s := by
  obtain ⟨B, B', r⟩ := h.has_root
  obtain ⟨s₂, l, _, N, R, N0, R0, b⟩ := settles h c r S still
  have S₂ := S.later l
  obtain ⟨D, D0, hD⟩ := from_bounds h r S₂ N0 R0 b
  have p2 := h.pos S₂.start; have η0 := heat0 W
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
    calc _ ≤ ‖W.Q s (x s)‖ := on_state nb sq (x s)
      _ ≤ 2 * ((R + heat W * (1 / s₂) * N) / s) := by linarith
      _ = _ := by rw [hE]; ring
  set M := E / s₂ + 2 * N with hM
  have M0 : 0 ≤ M := by positivity
  have RE : 0 ≤ R + E := by positivity
  refine ⟨s₂, l, (R + E) + (D + E * M), by positivity, fun σ s hs => ?_, fun σ A c f => ?_⟩
  · have hs0 := S₂.start.trans hs
    have sp := h.pos hs0
    have kk : ‖W.K s‖ ≤ 1 := by
      have := (h.K_le hs0).1; have := h.small
      have : 0 ≤ 1 / (W.k * W.s₀) ^ 2 * ‖W.H‖ := by positivity
      linarith
    have e : W.K s (side x y σ s) = W.K s (part B x y σ s) + W.K s (side x y σ s - part B x y σ s) := by rw [← map_add]; congr 1; abel
    have h1 := (b σ s hs).2.1
    have h2 := ((W.K s).le_opNorm (side x y σ s - part B x y σ s)).trans ((mul_le_mul kk (near σ s hs) (norm_nonneg _) zero_le_one).trans (one_mul _).le)
    rw [e]
    calc _ ≤ R / s + E / s := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = (R + E) / s := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by have : 0 ≤ D + E * M := by positivity
                                              linarith) sp.le
  · have c0 := f.c0
    obtain ⟨L, hL⟩ := hD σ A c f
    refine ⟨L, fun s hs => ?_⟩
    have hs0 := S₂.start.trans hs
    have sp := h.pos hs0
    set g := side x y σ s with hg
    set a := part B x y σ s with ha
    have n1 := near σ s hs
    have n2 : ‖g‖ + ‖a‖ ≤ M := by
      have h1 : ‖g‖ ≤ ‖g - a‖ + ‖a‖ := by simpa using norm_add_le (g - a) a
      have h2 : E / s ≤ E / s₂ := by gcongr
      have h3 := (b σ s hs).1
      linarith
    have hA : ∀ v : F, ‖A s v‖ ≤ c * ‖v‖ := fun v => ((A s).le_opNorm v).trans (mul_le_mul_of_nonneg_right (f.size s hs0) (norm_nonneg v))
    have e : inner ℂ g (A s g) - L = (inner ℂ a (A s a) - L) + (inner ℂ (g - a) (A s g) + inner ℂ a (A s (g - a))) := by
      rw [map_sub, inner_sub_left, inner_sub_right]; ring
    have h1 : ‖inner ℂ (g - a) (A s g)‖ ≤ E / s * (c * ‖g‖) := (norm_inner_le_norm _ _).trans (mul_le_mul n1 (hA g) (norm_nonneg _) (by positivity))
    have h2 : ‖inner ℂ a (A s (g - a))‖ ≤ ‖a‖ * (c * (E / s)) := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((hA _).trans (mul_le_mul_of_nonneg_left n1 c0)) (norm_nonneg _))
    rw [e]
    calc _ ≤ D * c / s + (E / s * (c * ‖g‖) + ‖a‖ * (c * (E / s))) := (norm_add_le _ _).trans (add_le_add (hL s hs) ((norm_add_le _ _).trans (add_le_add h1 h2)))
      _ = D * c / s + E * c / s * (‖g‖ + ‖a‖) := by ring
      _ ≤ D * c / s + E * c / s * M := by gcongr
      _ = (D + E * M) * c / s := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) c0) sp.le

#print axioms limit_of_rate
#print axioms from_bounds
#print axioms one_time
end Shares
