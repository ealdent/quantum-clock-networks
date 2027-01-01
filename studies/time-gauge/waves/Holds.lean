import Runs

/- Two solutions that are close at one size stay close at all larger sizes. -/
namespace Holds
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V}

/-- The states that the shape energy and the matter make of a state. -/
noncomputable def shaped (w : World n V) (f : Shape n → V) (x : Shape n) : V := ((w.U x : ℝ) : ℂ) • f x
noncomputable def heavy (w : World n V) (f : Shape n → V) (x : Shape n) : V := w.H (f x)

/-- The energy of the contents, as a fraction of the background. -/
noncomputable def load (w : World n V) (f : ℝ → Shape n → V) (s : ℝ) : ℝ :=
  w.b₁ s * (inner ℂ (pack (f s)) (pack (kin (f s)))).re + w.b₂ s * (inner ℂ (pack (f s)) (pack (shaped w (f s)))).re + w.b₃ s * (inner ℂ (pack (f s)) (pack (heavy w (f s)))).re

theorem shaped_at {f : Shape n → V} (c : Continuous f) (h : HasCompactSupport f) (x : Shape n) : pack (shaped w f) x = shaped w f x :=
  pack_at ((continuous_ofReal.comp w.smooth.continuous).smul c) (h.mono fun x hx => by
    rw [Function.mem_support] at hx ⊢; intro z; exact hx (by simp only [z, smul_zero])) x

theorem heavy_at {f : Shape n → V} (c : Continuous f) (h : HasCompactSupport f) (x : Shape n) : pack (heavy w f) x = heavy w f x :=
  pack_at (w.H.continuous.comp c) (h.comp_left (map_zero w.H)) x

theorem shaped_sym {f g : Shape n → V} (cf : Continuous f) (hf : HasCompactSupport f) (cg : Continuous g) (hg : HasCompactSupport g) :
    inner ℂ (pack f) (pack (shaped w g)) = inner ℂ (pack (shaped w f)) (pack g) := by
  rw [inner_is, inner_is]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [shaped_at cf hf, shaped_at cg hg, pack_at cf hf, pack_at cg hg, shaped, shaped, inner_smul_left, inner_smul_right, conj_ofReal]

theorem heavy_sym {f g : Shape n → V} (cf : Continuous f) (hf : HasCompactSupport f) (cg : Continuous g) (hg : HasCompactSupport g) :
    inner ℂ (pack f) (pack (heavy w g)) = inner ℂ (pack (heavy w f)) (pack g) := by
  rw [inner_is, inner_is]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [heavy_at cf hf, heavy_at cg hg, pack_at cf hf, pack_at cg hg]
  exact (w.sym (f x) (g x)).symm

theorem shaped_low {f : Shape n → V} (cf : Continuous f) (hf : HasCompactSupport f) : -w.low * ‖pack f‖ ^ 2 ≤ (inner ℂ (pack f) (pack (shaped w f))).re := by
  have e : ((inner ℂ (pack f) (pack (shaped w f))).re) + w.low * ‖pack f‖ ^ 2 = ∫ x, (w.U x + w.low) * ‖pack f x‖ ^ 2 := by
    have i := fits (pack f) (pack (shaped w f))
    have r : (inner ℂ (pack f) (pack (shaped w f))).re = ∫ x, w.U x * ‖pack f x‖ ^ 2 := by
      have r1 := integral_re i
      rw [inner_is, show (∫ x, inner ℂ (pack f x) (pack (shaped w f) x)).re = RCLike.re (∫ x, inner ℂ (pack f x) (pack (shaped w f) x)) from rfl, ← r1]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [shaped_at cf hf, pack_at cf hf, shaped, inner_smul_right, inner_self_eq_norm_sq_to_K]
      show ((w.U x : ℂ) * ((‖f x‖ : ℝ) : ℂ) ^ 2).re = _
      rw [← ofReal_pow, ← ofReal_mul, ofReal_re]
    have j : Integrable fun x => w.U x * ‖pack f x‖ ^ 2 := by
      refine (w.smooth.continuous.mul ((pack f).2.1.norm.pow 2)).integrable_of_hasCompactSupport ((pack f).2.2.mono fun x hx => ?_)
      rw [Function.mem_support] at hx ⊢
      intro z; exact hx (by simp [z])
    rw [r, norm_is, ← integral_const_mul, ← integral_add j ((sq_fits (pack f)).const_mul w.low)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have p : 0 ≤ ∫ x, (w.U x + w.low) * ‖pack f x‖ ^ 2 := integral_nonneg fun x => mul_nonneg (by have := w.above x; linarith) (sq_nonneg _)
  linarith

theorem heavy_low {f : Shape n → V} (cf : Continuous f) (hf : HasCompactSupport f) : -‖w.H‖ * ‖pack f‖ ^ 2 ≤ (inner ℂ (pack f) (pack (heavy w f))).re := by
  have m : ‖pack (heavy w f)‖ ≤ ‖w.H‖ * ‖pack f‖ := by
    have := norm_mono (f := pack (heavy w f)) (g := ((‖w.H‖ : ℝ) : ℂ) • pack f) fun x => by
      rw [heavy_at cf hf, smul_at, pack_at cf hf, norm_smul, norm_real, norm_norm]; exact w.H.le_opNorm _
    rwa [norm_smul, norm_real, norm_norm] at this
  have a := (abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (pack f) (pack (heavy w f)))
  have b := (abs_le.mp a).1
  have := mul_le_mul_of_nonneg_left m (norm_nonneg (pack f))
  nlinarith

theorem push_is {f v ρ : ℝ → Shape n → V} (a : w.Runs f v ρ) {s : ℝ} (h : 0 < s) :
    pack (w.push f s) = ((w.b₁ s : ℝ) : ℂ) • pack (kin (f s)) + ((w.b₂ s : ℝ) : ℂ) • pack (shaped w (f s)) + ((w.b₃ s : ℝ) : ℂ) • pack (heavy w (f s)) := by
  have g := a.good h
  have c := (a.smooth s h).continuous
  ext x
  rw [add_at, add_at, smul_at, smul_at, smul_at, g.2.2.2.2.2, g.2.2.2.2.1, shaped_at c g.1, heavy_at c g.1, World.push, shaped, heavy, smul_smul]
  push_cast; rfl

/-- The energies are symmetric between any two solutions. -/
theorem push_sym {f v ρ g u σ : ℝ → Shape n → V} (a : w.Runs f v ρ) (b : w.Runs g u σ) {s : ℝ} (h : 0 < s) :
    inner ℂ (pack (g s)) (pack (w.push f s)) = inner ℂ (pack (w.push g s)) (pack (f s)) := by
  have ga := (a.good h).1
  have gb := (b.good h).1
  have ca := a.smooth s h
  have cb := b.smooth s h
  rw [push_is a h, push_is b h, inner_add_right, inner_add_right, inner_add_left, inner_add_left]
  simp only [inner_smul_left, inner_smul_right, conj_ofReal]
  rw [kin_sym cb gb ca ga, shaped_sym cb.continuous gb ca.continuous ga, heavy_sym cb.continuous gb ca.continuous ga]

/-- How the powers change. -/
theorem fall {C p s : ℝ} (h : 0 < s) : HasDerivAt (fun s : ℝ => C * s ^ p) (p * (C * s ^ p) / s) s := by
  refine ((power p h).const_mul C).congr_deriv ?_
  rw [Real.rpow_sub h, Real.rpow_one]; ring

theorem b_pos {s : ℝ} (h : 0 < s) : 0 ≤ w.b₁ s ∧ 0 ≤ w.b₂ s ∧ 0 ≤ w.b₃ s := by
  have := w.c0
  have p : ∀ p : ℝ, 0 < s ^ p := fun p => Real.rpow_pos_of_pos h p
  have p1 := p (-2 * w.q - 2)
  have p2 := p (w.r - 2 * w.q)
  have p3 := p (-2 * w.q)
  simp only [World.b₁, World.b₂, World.b₃]
  exact ⟨by positivity, by positivity, by positivity⟩

theorem rq : w.r < 2 * w.q := by have := w.fast; have := w.r0; linarith

/-- The share of the energies that may be negative. It dies out. -/
noncomputable def dip (w : World n V) (s : ℝ) : ℝ := w.low * w.b₂ s + ‖w.H‖ * w.b₃ s

theorem dip_small (w : World n V) : ∀ᶠ s in atTop, dip w s ≤ 1 / 2 := by
  have q1 := w.q1
  have z : ∀ p : ℝ, p < 0 → Tendsto (fun s : ℝ => s ^ p) atTop (𝓝 0) := fun p hp => by
    have := tendsto_rpow_neg_atTop (by linarith : 0 < -p); rwa [neg_neg] at this
  have t : Tendsto (fun s : ℝ => w.low * (1 / w.k ^ 2 * s ^ (w.r - 2 * w.q)) + ‖w.H‖ * (1 / w.k ^ 2 * s ^ (-2 * w.q))) atTop (𝓝 0) := by
    have := (((z (w.r - 2 * w.q) (by have := rq (w := w); linarith)).const_mul (1 / w.k ^ 2)).const_mul w.low).add (((z (-2 * w.q) (by linarith)).const_mul (1 / w.k ^ 2)).const_mul ‖w.H‖)
    simpa using this
  exact (t.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).mono fun s h => h.le

/-- The size of a solution, its rate and its energy together. -/
noncomputable def size (w : World n V) (f v : ℝ → Shape n → V) (s : ℝ) : ℝ := Stays.total (fun s => pack (f s)) (fun s => pack (v s)) (load w f) s

variable {f v ρ : ℝ → Shape n → V}

theorem load_low (a : w.Runs f v ρ) {s : ℝ} (h : 0 < s) : -dip w s * ‖pack (f s)‖ ^ 2 ≤ load w f s := by
  have g := (a.good h).1
  have c := a.smooth s h
  obtain ⟨p1, p2, p3⟩ := b_pos (w := w) h
  have k := mul_nonneg p1 (kin_pos c g)
  have u := mul_le_mul_of_nonneg_left (shaped_low (w := w) c.continuous g) p2
  have m := mul_le_mul_of_nonneg_left (heavy_low (w := w) c.continuous g) p3
  simp only [load, dip]
  linarith

theorem size_low (a : w.Runs f v ρ) {s : ℝ} (h : 0 < s) (d : dip w s ≤ 1 / 2) : ‖pack (v s)‖ ^ 2 + 1 / 2 * ‖pack (f s)‖ ^ 2 ≤ size w f v s := by
  have l := load_low a h
  have := mul_le_mul_of_nonneg_right d (sq_nonneg ‖pack (f s)‖)
  simp only [size, Stays.total]
  linarith

theorem norm_le_size (a : w.Runs f v ρ) {s : ℝ} (h : 0 < s) (d : dip w s ≤ 1 / 2) : ‖pack (f s)‖ ≤ 2 * Real.sqrt (size w f v s) := by
  have l := size_low a h d
  have p : 0 ≤ size w f v s := le_trans (by positivity) l
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt p]
  nlinarith [sq_nonneg ‖pack (v s)‖, sq_nonneg ‖pack (f s)‖]

/-- How the energy of the contents changes. -/
theorem load_moves (a : w.Runs f v ρ) {s : ℝ} (h : 0 < s) :
    ∃ N', HasDerivAt (load w f) N' s ∧ N' ≤ 2 * w.pace s * (inner ℂ (pack (v s)) (pack (w.push f s))).re + (w.low * ((2 * w.q - w.r) * w.b₂ s / s) + ‖w.H‖ * (2 * w.q * w.b₃ s / s)) * ‖pack (f s)‖ ^ 2 := by
  have q1 := w.q1
  have rq := rq (w := w)
  obtain ⟨C, hC, z⟩ := a.near (s - s / 2) (s + s / 2) (by linarith)
  have g := (a.good h).1
  have c := a.smooth s h
  have dx := a.moves₁ h
  have s2 : 0 < s / 2 := by linarith
  have cU : ContinuousOn (fun p : ℝ × Shape n => ((w.U p.2 : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := (continuous_ofReal.comp (w.smooth.continuous.comp continuous_snd)).continuousOn
  have pos : ∀ᶠ t in 𝓝 s, 0 < t := lt_mem_nhds h
  have e1 := energy dx (a := fun t => pack (kin (f t))) (flows s2 hC (part_of h a.ck) fun t ht x hx => (z t ht x hx).2.1)
    (pos.mono fun t ht => kin_sym c g (a.smooth t ht) (a.good ht).1)
  have e2 := energy dx (a := fun t => pack (shaped w (f t))) (flows s2 hC (part_of h (cU.smul a.cf)) fun t ht x hx => by simp only [shaped, (z t ht x hx).1, smul_zero])
    (pos.mono fun t ht => shaped_sym c.continuous g (a.smooth t ht).continuous (a.good ht).1)
  have e3 := energy dx (a := fun t => pack (heavy w (f t))) (flows s2 hC (part_of h (w.H.continuous.comp_continuousOn a.cf)) fun t ht x hx => by simp only [heavy, (z t ht x hx).1, map_zero])
    (pos.mono fun t ht => heavy_sym c.continuous g (a.smooth t ht).continuous (a.good ht).1)
  have d1 : HasDerivAt w.b₁ ((-2 * w.q - 2) * w.b₁ s / s) s := fall h
  have d2 : HasDerivAt w.b₂ ((w.r - 2 * w.q) * w.b₂ s / s) s := fall h
  have d3 : HasDerivAt w.b₃ (-2 * w.q * w.b₃ s / s) s := fall h
  refine ⟨_, ((d1.mul e1).add (d2.mul e2)).add (d3.mul e3), ?_⟩
  obtain ⟨p1, p2, p3⟩ := b_pos (w := w) h
  have k := kin_pos c g
  have u := shaped_low (w := w) c.continuous g
  have m := heavy_low (w := w) c.continuous g
  have l1 : (-2 * w.q - 2) * w.b₁ s / s * (inner ℂ (pack (f s)) (pack (kin (f s)))).re ≤ 0 := by
    have : 0 ≤ (2 * w.q + 2) * w.b₁ s / s * (inner ℂ (pack (f s)) (pack (kin (f s)))).re := mul_nonneg (div_nonneg (mul_nonneg (by linarith) p1) h.le) k
    have e : (-2 * w.q - 2) * w.b₁ s / s * (inner ℂ (pack (f s)) (pack (kin (f s)))).re = -((2 * w.q + 2) * w.b₁ s / s * (inner ℂ (pack (f s)) (pack (kin (f s)))).re) := by ring
    linarith
  have l2 := mul_le_mul_of_nonneg_left u (div_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * w.q - w.r) p2) h.le)
  have l3 := mul_le_mul_of_nonneg_left m (div_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * w.q) p3) h.le)
  have pr : (inner ℂ (pack (v s)) (pack (w.push f s))).re = w.b₁ s * (inner ℂ (pack (v s)) (pack (kin (f s)))).re + w.b₂ s * (inner ℂ (pack (v s)) (pack (shaped w (f s)))).re + w.b₃ s * (inner ℂ (pack (v s)) (pack (heavy w (f s)))).re := by
    rw [push_is a h, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, add_re, add_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul]
  have sm : ∀ y : States n V, (inner ℂ (((w.pace s : ℝ) : ℂ) • pack (v s)) y).re = w.pace s * (inner ℂ (pack (v s)) y).re := fun y => by
    rw [inner_smul_left, conj_ofReal, re_ofReal_mul]
  rw [pr, sm, sm, sm]
  have a2 : (w.r - 2 * w.q) * w.b₂ s / s * (inner ℂ (pack (f s)) (pack (shaped w (f s)))).re = -((2 * w.q - w.r) * w.b₂ s / s * (inner ℂ (pack (f s)) (pack (shaped w (f s)))).re) := by ring
  have a3 : -2 * w.q * w.b₃ s / s * (inner ℂ (pack (f s)) (pack (heavy w (f s)))).re = -(2 * w.q * w.b₃ s / s * (inner ℂ (pack (f s)) (pack (heavy w (f s)))).re) := by ring
  linarith

/-- **A solution cannot grow by more than its disturbances add up to.** If the
    disturbance times the pace is at most (A ‖f‖ + B) s^(-m) with m > 1, then
    from the size a on the solution stays below a bound that depends on its size
    at a and on B a^(1-m)/(m-1). The energies of the waves do not enter. -/
theorem bound (a : w.Runs f v ρ) {A B m : ℝ} (m1 : 1 < m) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (hr : ∀ s, 1 ≤ s → w.pace s * ‖pack (ρ s)‖ ≤ (A * ‖pack (f s)‖ + B) * s ^ (-m))
    {S t : ℝ} (S1 : 1 ≤ S) (d : ∀ s, S ≤ s → dip w s ≤ 1 / 2) (St : S ≤ t) :
    Real.sqrt (size w f v t) ≤ Real.exp (2 * A / (m - 1) + 1 / 2) * (Real.sqrt (size w f v S) + B / (m - 1) * S ^ (1 - m)) := by
  have m0 : 0 < m - 1 := by linarith
  have q1 := w.q1
  have rq := rq (w := w)
  have pos : ∀ s ∈ Set.Icc S t, 0 < s := fun s h => by linarith [h.1]
  have w0 : ∀ s, 0 < s → 0 < w.pace s := fun s h => mul_pos w.k0 (Real.rpow_pos_of_pos h _)
  choose! N' dN hN using fun s (h : 0 < s) => load_moves a h
  let ℓ : ℝ → ℝ := fun s => w.low * ((2 * w.q - w.r) * w.b₂ s / s) + ‖w.H‖ * (2 * w.q * w.b₃ s / s)
  let L : ℝ → ℝ := fun s => 2 * (A / (1 - m) * s ^ (1 - m)) - dip w s
  let R : ℝ → ℝ := fun s => B / (1 - m) * s ^ (1 - m)
  have pr : ∀ (C s : ℝ), 0 < s → HasDerivAt (fun s => C / (1 - m) * s ^ (1 - m)) (C * s ^ (-m)) s := fun C s h => by
    refine ((power (1 - m) h).const_mul (C / (1 - m))).congr_deriv ?_
    have : 1 - m ≠ 0 := by linarith
    rw [show 1 - m - 1 = -m by ring]; field_simp
  have key := Stays.stays (x := fun s => pack (f s)) (y := fun s => pack (v s)) (z := fun s => pack (w.push f s)) (r := fun s => pack (ρ s)) (N := load w f) (N' := N') (ω := w.pace)
    (ε₁ := fun s => A * s ^ (-m) / w.pace s) (ε₂ := fun s => B * s ^ (-m) / w.pace s) (ℓ := ℓ) (L := L) (R := R) St
    (fun s h => (w0 s (pos s h)).le) (fun s h => a.moves₁ (pos s h)) (fun s h => a.moves₂ (pos s h)) (fun s h => dN s (pos s h)) (fun s h => hN s (pos s h))
    (fun s h => by
      have l := load_low a (pos s h)
      have := mul_le_mul_of_nonneg_right (d s h.1) (sq_nonneg ‖pack (f s)‖)
      simp only; linarith)
    (fun s h => by
      have p := w0 s (pos s h)
      have := hr s (S1.trans h.1)
      rw [show A * s ^ (-m) / w.pace s * ‖pack (f s)‖ + B * s ^ (-m) / w.pace s = (A * ‖pack (f s)‖ + B) * s ^ (-m) / w.pace s by ring, le_div_iff₀ p]
      linarith)
    (fun s h => by have := w0 s (pos s h); have := Real.rpow_pos_of_pos (pos s h) (-m); positivity)
    (fun s h => by have := w0 s (pos s h); have := Real.rpow_pos_of_pos (pos s h) (-m); positivity)
    (fun s h => by
      obtain ⟨-, p2, p3⟩ := b_pos (w := w) (pos s h)
      have := w.low0
      have s0 := pos s h
      exact add_nonneg (mul_nonneg w.low0 (div_nonneg (mul_nonneg (by linarith) p2) s0.le)) (mul_nonneg (norm_nonneg _) (div_nonneg (mul_nonneg (by linarith) p3) s0.le)))
    (fun s h => by
      have s0 := pos s h
      have d2 : HasDerivAt w.b₂ ((w.r - 2 * w.q) * w.b₂ s / s) s := fall s0
      have d3 : HasDerivAt w.b₃ (-2 * w.q * w.b₃ s / s) s := fall s0
      refine (((pr A s s0).const_mul 2).sub ((d2.const_mul w.low).add (d3.const_mul ‖w.H‖))).congr_deriv ?_
      have := (w0 s s0).ne'
      simp only [ℓ]; field_simp; ring)
    (fun s h => (pr B s (pos s h)).congr_deriv (by have := (w0 s (pos s h)).ne'; field_simp))
  have P : ∀ s : ℝ, 0 < s → 0 < s ^ (1 - m) := fun s h => Real.rpow_pos_of_pos h _
  have t0 : 0 < t := by linarith
  have S0 : 0 < S := by linarith
  have small : S ^ (1 - m) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos S1 (by linarith)
  have neg : ∀ C : ℝ, C / (1 - m) = -(C / (m - 1)) := fun C => by rw [show 1 - m = -(m - 1) by ring, div_neg]
  have dip0 : 0 ≤ dip w t := by
    obtain ⟨-, p2, p3⟩ := b_pos (w := w) t0
    exact add_nonneg (mul_nonneg w.low0 p2) (mul_nonneg (norm_nonneg _) p3)
  have Lt : L t - L S ≤ 2 * A / (m - 1) + 1 / 2 := by
    have c0 : 0 ≤ A / (m - 1) := by positivity
    have := d S le_rfl
    have := mul_le_mul_of_nonneg_left small c0
    have := mul_nonneg c0 (P t t0).le
    simp only [L]
    rw [neg, mul_div_assoc]
    linarith
  have Rt : R t - R S ≤ B / (m - 1) * S ^ (1 - m) := by
    have := mul_nonneg (by positivity : 0 ≤ B / (m - 1)) (P t t0).le
    simp only [R]; rw [neg]; linarith
  have R0 : 0 ≤ Real.sqrt (size w f v S) + B / (m - 1) * S ^ (1 - m) := by have := P S S0; positivity
  exact key.trans (mul_le_mul (Real.exp_le_exp.mpr Lt) (add_le_add le_rfl Rt) (by
    have mono : R S ≤ R t := by
      have := Real.rpow_le_rpow_of_nonpos S0 St (by linarith : 1 - m ≤ 0)
      simp only [R]; rw [neg]
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ B / (m - 1))
      linarith
    have := Real.sqrt_nonneg (Stays.total (fun s => pack (f s)) (fun s => pack (v s)) (load w f) S)
    linarith) (Real.exp_pos _).le)

/-- A solution that is disturbed only a little stays bounded for ever. -/
theorem top (a : w.Runs f v ρ) {A B m : ℝ} (m1 : 1 < m) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (hr : ∀ s, 1 ≤ s → w.pace s * ‖pack (ρ s)‖ ≤ (A * ‖pack (f s)‖ + B) * s ^ (-m))
    {S : ℝ} (S1 : 1 ≤ S) (d : ∀ s, S ≤ s → dip w s ≤ 1 / 2) : ∃ M, 0 ≤ M ∧ ∀ s, S ≤ s → ‖pack (f s)‖ ≤ M := by
  refine ⟨2 * (Real.exp (2 * A / (m - 1) + 1 / 2) * (Real.sqrt (size w f v S) + B / (m - 1) * S ^ (1 - m))), ?_, fun s hs => (norm_le_size a (by linarith) (d s hs)).trans (mul_le_mul_of_nonneg_left (bound a m1 A0 B0 hr S1 d hs) two_pos.le)⟩
  have := Real.rpow_pos_of_pos (by linarith : 0 < S) (1 - m)
  have : 0 ≤ B / (m - 1) := div_nonneg B0 (by linarith)
  positivity

/-- How fast the share that a solution has of another one can change. -/
theorem slow {g σ : ℝ → Shape n → V} {A B M N m : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (N0 : 0 ≤ N) {s : ℝ} (s0 : 0 < s)
    (x2 : w.pace s * ‖pack (ρ s)‖ ≤ A * ‖pack (f s)‖ * s ^ (-m)) (x1 : w.pace s * ‖pack (σ s)‖ ≤ B * s ^ (-m)) (hM : ‖pack (f s)‖ ≤ M) (hN : ‖pack (g s)‖ ≤ N) :
    ‖((w.pace s : ℝ) : ℂ) * (inner ℂ (pack (σ s)) (pack (f s)) - inner ℂ (pack (g s)) (pack (ρ s)))‖ ≤ (B * M + N * (A * M)) * s ^ (-m) := by
  have w0 : 0 < w.pace s := mul_pos w.k0 (Real.rpow_pos_of_pos s0 _)
  have p := Real.rpow_pos_of_pos s0 (-m)
  have i1 := norm_inner_le_norm (𝕜 := ℂ) (pack (σ s)) (pack (f s))
  have i2 := norm_inner_le_norm (𝕜 := ℂ) (pack (g s)) (pack (ρ s))
  have y1 : w.pace s * ‖pack (σ s)‖ * ‖pack (f s)‖ ≤ B * s ^ (-m) * M := mul_le_mul x1 hM (norm_nonneg _) (mul_nonneg B0 p.le)
  have y2 : ‖pack (g s)‖ * (w.pace s * ‖pack (ρ s)‖) ≤ N * (A * M * s ^ (-m)) :=
    mul_le_mul hN (x2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM A0) p.le)) (mul_nonneg w0.le (norm_nonneg _)) N0
  rw [norm_mul, norm_real, Real.norm_of_nonneg w0.le]
  have z := mul_le_mul_of_nonneg_left ((norm_sub_le (inner ℂ (pack (σ s)) (pack (f s))) (inner ℂ (pack (g s)) (pack (ρ s)))).trans (add_le_add i1 i2)) w0.le
  refine z.trans ?_
  have e : w.pace s * (‖pack (σ s)‖ * ‖pack (f s)‖ + ‖pack (g s)‖ * ‖pack (ρ s)‖) = w.pace s * ‖pack (σ s)‖ * ‖pack (f s)‖ + ‖pack (g s)‖ * (w.pace s * ‖pack (ρ s)‖) := by ring
  rw [e]
  refine (add_le_add y1 y2).trans (le_of_eq ?_)
  ring

/-- A cross product settles if its rate is at most K s^(-m) with m > 1. -/
theorem rests {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {X Y Z P x y z r : ℝ → F} {ω : ℝ → ℝ} {K m S : ℝ} (m1 : 1 < m) (K0 : 0 ≤ K) (S0 : 0 < S)
    (hx : ∀ s, S ≤ s → HasDerivAt x ((ω s : ℂ) • y s) s) (hy : ∀ s, S ≤ s → HasDerivAt y (-((ω s : ℂ) • (x s + z s + r s))) s)
    (hX : ∀ s, S ≤ s → HasDerivAt X ((ω s : ℂ) • Y s) s) (hY : ∀ s, S ≤ s → HasDerivAt Y (-((ω s : ℂ) • (X s + Z s + P s))) s)
    (sym : ∀ s, S ≤ s → inner ℂ (X s) (z s) = inner ℂ (Z s) (x s)) (e : ∀ s, S ≤ s → ‖(ω s : ℂ) * (inner ℂ (P s) (x s) - inner ℂ (X s) (r s))‖ ≤ K * s ^ (-m)) :
    ∃ L, Tendsto (Stays.cross X Y x y) atTop (𝓝 L) := by
  have pos : ∀ s, S ≤ s → 0 < s := fun s h => by linarith
  refine Stays.settles (a := S) (g := 0) (G := fun s => K / (1 - m) * s ^ (1 - m)) (e := fun s => K * s ^ (-m))
    (fun s h => Stays.crossed (hx s h) (hy s h) (hX s h) (hY s h) (sym s h)) (fun s h => ?_) (fun s h => ?_) e
  · refine ((power (1 - m) (pos s h)).const_mul (K / (1 - m))).congr_deriv ?_
    have : 1 - m ≠ 0 := by linarith
    rw [show 1 - m - 1 = -m by ring]; field_simp
  · exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos K0 (by linarith)) (Real.rpow_nonneg (pos s h).le _)

/-- The share that the solution f, v has of the solution g, u. -/
noncomputable def share (g u f v : ℝ → Shape n → V) : ℝ → ℂ :=
  Stays.cross (F := States n V) (fun s => pack (g s)) (fun s => pack (u s)) (fun s => pack (f s)) (fun s => pack (v s))

/-- **Every solution has a definite share of every nearly solution**, in the end. -/
theorem meets {g u σ : ℝ → Shape n → V} (a : w.Runs f v ρ) (b : w.Runs g u σ) {A B m : ℝ} (m1 : 1 < m) (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (ha : ∀ s, 1 ≤ s → w.pace s * ‖pack (ρ s)‖ ≤ A * ‖pack (f s)‖ * s ^ (-m)) (hb : ∀ s, 1 ≤ s → w.pace s * ‖pack (σ s)‖ ≤ B * s ^ (-m)) :
    ∃ L, Tendsto (share g u f v) atTop (𝓝 L) := by
  obtain ⟨S, S1, d⟩ : ∃ S, 1 ≤ S ∧ ∀ s, S ≤ s → dip w s ≤ 1 / 2 := by
    obtain ⟨S₀, hS⟩ := eventually_atTop.mp (dip_small w)
    exact ⟨max S₀ 1, le_max_right _ _, fun s h => hS s ((le_max_left _ _).trans h)⟩
  obtain ⟨M, M0, hM⟩ := top a m1 A0 le_rfl (fun s h => by rw [add_zero]; exact ha s h) S1 d
  obtain ⟨N, N0, hN⟩ := top b m1 le_rfl B0 (fun s h => by rw [zero_mul, zero_add]; exact hb s h) S1 d
  have K0 : 0 ≤ B * M + N * (A * M) := add_nonneg (mul_nonneg B0 M0) (mul_nonneg N0 (mul_nonneg A0 M0))
  have pos : ∀ s, S ≤ s → 0 < s := fun s h => by linarith
  exact rests (F := States n V) (z := fun s => pack (w.push f s)) (r := fun s => pack (ρ s)) (Z := fun s => pack (w.push g s)) (P := fun s => pack (σ s)) (ω := w.pace) m1 K0 (by linarith)
    (fun s h => a.moves₁ (pos s h)) (fun s h => a.moves₂ (pos s h)) (fun s h => b.moves₁ (pos s h)) (fun s h => b.moves₂ (pos s h))
    (fun s h => push_sym a b (pos s h)) (fun s h => slow A0 B0 N0 (pos s h) (ha s (S1.trans h)) (hb s (S1.trans h)) (hM s h) (hN s h))

#print axioms push_sym
#print axioms load_low
#print axioms load_moves
#print axioms bound
#print axioms meets
end Holds
