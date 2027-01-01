import Level
import Work

/- The energy of the waves, measured on their own scale, stays bounded for ever,
   for every solution. -/
namespace Stands
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Fixed Smooth Level
open scoped ContDiff

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {C G : ℝ} {f v ρ : ℝ → Shape n → V}

/-! ## The level of a solution is again nearly a solution -/

theorem pace_pos {s : ℝ} (h : 0 < s) : 0 < w.pace s := mul_pos w.k0 (Real.rpow_pos_of_pos h _)

theorem push_sm (hU : ContDiff ℝ ∞ w.U) (hf : Sm f) : Sm (w.push f) := by
  have a := (size_fac (n := n) (pow_fac (w.c / w.k ^ 2) (-2 * w.q - 2))).smul hf.kin
  have b := (size_fac (n := n) (pow_fac (1 / w.k ^ 2) (w.r - 2 * w.q))).smul ((shape_fac hU).smul hf)
  have hH : Sm fun s x => w.H (f s x) := (w.H.restrictScalars ℝ).contDiff.comp_contDiffOn hf
  have c := (size_fac (n := n) (pow_fac (1 / w.k ^ 2) (-2 * w.q))).smul hH
  refine ((a.add b).add c).congr fun s _ x => ?_
  simp only [World.push, World.b₁, World.b₂, World.b₃]; push_cast; module

/-- The rate and the disturbance are as smooth as the solution. -/
theorem all_smooth (hU : ContDiff ℝ ∞ w.U) (a : w.Runs f v ρ) (hf : Sm f) : Sm v ∧ Sm ρ := by
  have pi : ∀ s, 0 < s → w.k⁻¹ * s ^ (-w.q) * w.pace s = 1 := fun s h => by
    have k0 := w.k0
    have : s ^ (-w.q) * s ^ w.q = 1 := by rw [← Real.rpow_add h, neg_add_cancel, Real.rpow_zero]
    simp only [World.pace]
    calc _ = (w.k⁻¹ * w.k) * (s ^ (-w.q) * s ^ w.q) := by ring
      _ = 1 := by rw [this, inv_mul_cancel₀ k0.ne', one_mul]
  have c := size_fac (n := n) (pow_fac w.k⁻¹ (-w.q))
  have hv : Sm v := (c.smul (hf.rate a.df)).congr fun s h x => by
    rw [smul_smul, ← ofReal_mul, pi s h, ofReal_one, one_smul]
  refine ⟨hv, (((c.smul (hv.rate a.dv)).neg.sub hf).sub (push_sm hU hf)).congr fun s h x => ?_⟩
  rw [smul_neg, smul_smul, ← ofReal_mul, pi s h, ofReal_one, one_smul]; abel

theorem level_sm (T : Firm w C) (hf : Sm f) : Sm fun s => level w C s (f s) :=
  ((shape_fac (T.smooth.add contDiff_const)).smul hf).add ((size_fac (n := n) (pow_fac w.c (-(w.r + 2)))).smul hf.kin)

theorem level_near (h : Near f) : Near fun s => level w C s (f s) :=
  (h.of (G := fun s => high w C (f s)) fun s x z => by simp only [high, z, smul_zero]).add (h.kin.of (G := fun s x => ((thin w s : ℝ) : ℂ) • kin (f s) x) fun s x z => by simp only [z, smul_zero])

/-- The rate at which the kinetic energy thins out, relative to the pace. -/
noncomputable def loss (w : World n V) (s : ℝ) : ℝ := (w.r + 2) * w.c / w.k * s ^ (-(w.r + 3 + w.q))
/-- The rate of the level, and its disturbance. -/
noncomputable def lrate (w : World n V) (C : ℝ) (f v : ℝ → Shape n → V) (s : ℝ) (x : Shape n) : V := level w C s (v s) x - ((loss w s : ℝ) : ℂ) • kin (f s) x
noncomputable def lrest (w : World n V) (C : ℝ) (f v ρ : ℝ → Shape n → V) (s : ℝ) (x : Shape n) : V :=
  level w C s (ρ s) x + ((2 * loss w s : ℝ) : ℂ) • kin (v s) x - (((w.r + 3 + w.q) * loss w s / s / w.pace s : ℝ) : ℂ) • kin (f s) x

theorem level_moves {g : ℝ → Shape n → V} (hf : Sm f) (d : ∀ s, 0 < s → ∀ x, HasDerivAt (fun s => f s x) (g s x) s) {s : ℝ} (h : 0 < s) (x : Shape n) :
    HasDerivAt (fun s => level w C s (f s) x) (level w C s (g s) x - ((w.pace s * loss w s : ℝ) : ℂ) • kin (f s) x) s := by
  have t : HasDerivAt (thin w) (-(w.pace s * loss w s)) s := by
    refine (Holds.fall (C := w.c) (p := -(w.r + 2)) h).congr_deriv ?_
    have k0 := w.k0
    have : s ^ (-(w.r + 2)) = s ^ w.q * s ^ (-(w.r + 3 + w.q)) * s := by
      nth_rewrite 4 [← Real.rpow_one s]
      rw [← Real.rpow_add h, ← Real.rpow_add h]; ring_nf
    simp only [World.pace, loss]; rw [this]; field_simp
  refine (((d s h x).const_smul ((w.U x + C : ℝ) : ℂ)).add (t.ofReal_comp.smul (swap_kin hf d h x))).congr_deriv ?_
  simp only [level, high]; push_cast; module

theorem level_neg {f g h : Shape n → V} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (a s : ℝ) (x : Shape n) :
    level w C s (fun x => -((a : ℂ) • (f x + g x + h x))) x = -((a : ℂ) • (level w C s f x + level w C s g x + level w C s h x)) := by
  have e : (fun x => -((a : ℂ) • (f x + g x + h x))) = fun x => (-(a : ℂ)) • ((fun x => (fun x => f x + (1 : ℂ) • g x) x + (1 : ℂ) • h x) x) := by funext x; module
  have h1 := hf.add (hg.const_smul (1 : ℂ))
  rw [e, level, Equation.kin_scale (h1.add (hh.const_smul (1 : ℂ))), kin_add h1 hh, kin_add hf hg]
  simp only [level, high]; module

/-- **The level of a solution obeys the constraint, up to a disturbance.** -/
theorem lifted (T : Firm w C) (a : w.Runs f v ρ) (hf : Sm f) : w.Runs (fun s => level w C s (f s)) (lrate w C f v) (lrest w C f v ρ) := by
  obtain ⟨hv, hρ⟩ := all_smooth T.smooth a hf
  have nf : Near f := fun A B h => (a.near A B h).imp fun _ c => ⟨c.1, fun s hs x hx => (c.2 s hs x hx).1⟩
  have nv : Near v := fun A B h => (a.near A B h).imp fun _ c => ⟨c.1, fun s hs x hx => (c.2 s hs x hx).2.2.1⟩
  have nρ : Near ρ := fun A B h => (a.near A B h).imp fun _ c => ⟨c.1, fun s hs x hx => (c.2 s hs x hx).2.2.2⟩
  have cl := pow_fac ((w.r + 2) * w.c / w.k) (-(w.r + 3 + w.q))
  have sl : Sm (n := n) fun s _ => ((loss w s : ℝ) : ℂ) := size_fac cl
  have pinv : ContDiffOn ℝ ∞ (fun s : ℝ => (w.r + 3 + w.q) * loss w s / s / w.pace s) (Set.Ioi 0) :=
    ((contDiffOn_const.mul cl).div contDiffOn_id fun s h => ne_of_gt h).div (pow_fac w.k w.q) fun s h => (pace_pos h).ne'
  have s1 := level_sm T hf
  have s2 : Sm (lrate w C f v) := (level_sm T hv).sub (sl.smul hf.kin)
  have s3 : Sm (lrest w C f v ρ) := ((level_sm T hρ).add ((size_fac (contDiffOn_const.mul cl)).smul hv.kin)).sub ((size_fac pinv).smul hf.kin)
  refine ⟨fun s h => s1.two h, s1.cont, s1.kin.cont, s2.cont, s3.cont, fun A B h => ?_, fun s h x => ?_, fun s h x => ?_⟩
  · obtain ⟨C₁, h1, z1⟩ := level_near (w := w) (C := C) nf A B h
    obtain ⟨C₂, h2, z2⟩ := (level_near (w := w) (C := C) nf).kin A B h
    obtain ⟨C₃, h3, z3⟩ := level_near (w := w) (C := C) nv A B h
    obtain ⟨C₄, h4, z4⟩ := level_near (w := w) (C := C) nρ A B h
    obtain ⟨C₅, h5, z5⟩ := nf.kin A B h
    obtain ⟨C₆, h6, z6⟩ := nv.kin A B h
    refine ⟨C₁ ∪ C₂ ∪ C₃ ∪ C₄ ∪ C₅ ∪ C₆, ((((h1.union h2).union h3).union h4).union h5).union h6, fun s hs x hx => ?_⟩
    simp only [Set.mem_union, not_or] at hx
    obtain ⟨⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩, x6⟩ := hx
    refine ⟨z1 s hs x x1, z2 s hs x x2, ?_, ?_⟩
    · have := z3 s hs x x3; have k := z5 s hs x x5
      simp only [lrate] at this k ⊢; rw [this, k, smul_zero, sub_zero]
    · have := z4 s hs x x4; have k := z5 s hs x x5; have k' := z6 s hs x x6
      simp only [lrest] at this k k' ⊢; rw [this, k, k', smul_zero, smul_zero, add_zero, sub_zero]
  · refine (level_moves (w := w) (C := C) hf a.df h x).congr_deriv ?_
    have e : level w C s (fun x => ((w.pace s : ℝ) : ℂ) • v s x) x = ((w.pace s : ℝ) : ℂ) • level w C s (v s) x := by
      rw [level, Equation.kin_scale (hv.two h)]; simp only [level, high]; module
    rw [e, lrate]; push_cast; module
  · have d1 := level_moves (w := w) (C := C) hv a.dv h x
    have d2 : HasDerivAt (loss w) (-(w.r + 3 + w.q) * loss w s / s) s := Holds.fall h
    have d3 := d2.ofReal_comp.smul (swap_kin hf a.df h x)
    refine (d1.sub d3).congr_deriv ?_
    have p0 : ((w.pace s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pace_pos h).ne'
    have e : ((w.pace s : ℝ) : ℂ) * (((w.r + 3 + w.q) * loss w s / s / w.pace s : ℝ) : ℂ) = (((w.r + 3 + w.q) * loss w s / s : ℝ) : ℂ) := by push_cast; field_simp
    rw [level_neg (hf.two h) ((push_sm T.smooth hf).two h) (hρ.two h), push_level T h (hf.slice h), Equation.kin_scale (hv.two h), lrest]
    have e' : ((-(w.r + 3 + w.q) * loss w s / s : ℝ) : ℂ) = -(((w.r + 3 + w.q) * loss w s / s : ℝ) : ℂ) := by push_cast; ring
    rw [e', ← e]
    push_cast; module

/-! ## The work of the disturbance -/

/-- **The thinning of the kinetic energy only takes energy away**, up to parts
    that die out. K and P stand for the two energies of the solution and of its rate. -/
theorem worked {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {Kf Kv Pv R : F} {p al be γ A N : ℝ} (p0 : 0 ≤ p) (a0 : 0 ≤ al) (a1 : al ≤ 1) (b0 : 0 ≤ be) (γ0 : 0 ≤ γ) (N0 : 0 ≤ N)
    (h1 : ‖Pv + Kv - (al : ℂ) • Kf‖ ≤ N) (h2 : ‖Kf‖ ≤ 2 * N) (h3 : -(γ * ‖Pv‖ ^ 2) ≤ (inner ℂ Kv Pv).re) (h4 : ‖Pv‖ ^ 2 ≤ 2 * ‖Pv + Kv‖ ^ 2) (h5 : p * ‖R‖ ≤ A * (2 * N)) :
    -(2 * p * (inner ℂ (Pv + Kv - (al : ℂ) • Kf) (R + ((2 * al : ℝ) : ℂ) • Kv - (be : ℂ) • Kf)).re) ≤ 2 * (2 * A + 2 * (p * al) * (18 * γ + al ^ 2) + 2 * (p * be)) * N ^ 2 := by
  set W := Pv + Kv - (al : ℂ) • Kf with hW
  have e : (inner ℂ W (R + ((2 * al : ℝ) : ℂ) • Kv - (be : ℂ) • Kf)).re = (inner ℂ W R).re + 2 * al * (inner ℂ W Kv).re - be * (inner ℂ W Kf).re := by
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, sub_re, add_re, re_ofReal_mul, re_ofReal_mul]
  have cs : ∀ X Y : F, |(inner ℂ X Y).re| ≤ ‖X‖ * ‖Y‖ := fun X Y => (abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) X Y)
  have i1 : -(p * (inner ℂ W R).re) ≤ N * (A * (2 * N)) := by
    have := (neg_le_abs _).trans (cs W R)
    have k := mul_le_mul_of_nonneg_left this p0
    have l := mul_le_mul h1 h5 (by positivity) N0
    linarith
  have np : ‖Pv + Kv‖ ≤ 3 * N := by
    have : Pv + Kv = W + (al : ℂ) • Kf := by rw [hW]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_real, Real.norm_of_nonneg a0]
    have := mul_le_mul a1 h2 (norm_nonneg _) zero_le_one
    linarith
  have p2 : ‖Pv‖ ^ 2 ≤ 18 * N ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) np 2
    nlinarith
  have i2 : -((18 * γ + al ^ 2) * N ^ 2) ≤ (inner ℂ W Kv).re := by
    have s : (inner ℂ W Kv).re = (inner ℂ Kv Pv).re + ‖Kv‖ ^ 2 - al * (inner ℂ Kf Kv).re := by
      have s1 : (inner ℂ Pv Kv).re = (inner ℂ Kv Pv).re := inner_re_symm (𝕜 := ℂ) Pv Kv
      have s2 : (inner ℂ Kv Kv).re = ‖Kv‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) Kv
      rw [hW, inner_sub_left, inner_add_left, inner_smul_left, conj_ofReal, sub_re, add_re, re_ofReal_mul, s1, s2]
    have k := (le_abs_self _).trans (cs Kf Kv)
    have k1 := mul_le_mul_of_nonneg_left k a0
    have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg Kv)) a0
    have k3 := mul_le_mul_of_nonneg_left p2 γ0
    rw [s]
    nlinarith [sq_nonneg (‖Kv‖ - al * N)]
  have i3 : (inner ℂ W Kf).re ≤ N * (2 * N) := ((le_abs_self _).trans (cs W Kf)).trans (mul_le_mul h1 h2 (norm_nonneg _) N0)
  have j2 := mul_le_mul_of_nonneg_left i2 (mul_nonneg p0 a0)
  have j3 := mul_le_mul_of_nonneg_left i3 (mul_nonneg p0 b0)
  rw [e]
  nlinarith

/-- **What else acts must thin out.** Times the pace it falls like s^(-m), also
    for the level and for the slopes of the solution. -/
structure Quiet (w : World n V) (C : ℝ) (f ρ : ℝ → Shape n → V) (A m : ℝ) : Prop where
  A0 : 0 ≤ A
  one : 1 < m
  top : m ≤ w.q + 2
  plain : ∀ s, 1 ≤ s → w.pace s * ‖pack (ρ s)‖ ≤ A * ‖pack (f s)‖ * s ^ (-m)
  level : ∀ᶠ s in atTop, w.pace s * ‖pack (level w C s (ρ s))‖ ≤ A * ‖pack (level w C s (f s))‖ * s ^ (-m)
  slope : ∀ s, 1 ≤ s → ∀ j, w.pace s * ‖pack (dir (axis j) (ρ s))‖ ≤ A * (‖pack (dir (axis j) (f s))‖ + ‖pack (f s)‖) * s ^ (-m)

theorem dies (K : ℝ) {p : ℝ} (hp : p < 0) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ s : ℝ in atTop, K * s ^ p ≤ ε := by
  have t := tendsto_rpow_neg_atTop (by linarith : 0 < -p)
  rw [neg_neg] at t
  have := t.const_mul K
  rw [mul_zero] at this
  exact (this.eventually_lt_const ε0).mono fun s h => h.le

/-- **The energy of the waves stays bounded.** For every solution both parts of
    it, the shape and the motion, stay below one number from some size on. -/
theorem stands (T : Tame w C G) (a : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Quiet w C f ρ A m) :
    ∃ S M : ℝ, 1 ≤ S ∧ 0 ≤ M ∧ ∀ s, S ≤ s → ‖pack (high w C (f s))‖ ≤ M ∧ ‖pack (high w C (v s))‖ ≤ M ∧ ‖((thin w s : ℝ) : ℂ) • pack (kin (f s))‖ ≤ M := by
  obtain ⟨hv, hρ⟩ := all_smooth T.smooth a hf
  have k0 := w.k0
  have r0 := w.r0
  have c0 := w.c0
  have q1 := w.q1
  have A0 := Q.A0
  have m1 := Q.one
  let g := n * G ^ 2 / 4
  have g0 : 0 ≤ g := by simp only [g]; positivity
  let al : ℝ → ℝ := fun s => (w.r + 2) / w.k * s ^ (-(1 + w.q))
  let be : ℝ → ℝ := fun s => (w.r + 3 + w.q) * al s / s / w.pace s
  have ev := ((Holds.dip_small w).and Q.level).and ((dies (g * w.c) (p := -(w.r + 2)) (by linarith) (by norm_num : (0 : ℝ) < 1 / 4)).and (dies ((w.r + 2) / w.k) (p := -(1 + w.q)) (by linarith) one_pos))
  obtain ⟨S₀, hS⟩ := eventually_atTop.mp ev
  have S1 := le_max_right S₀ 1
  have big : ∀ s, max S₀ 1 ≤ s → 1 ≤ s ∧ Holds.dip w s ≤ 1 / 2 ∧ w.pace s * ‖pack (level w C s (ρ s))‖ ≤ A * ‖pack (level w C s (f s))‖ * s ^ (-m) ∧ g * thin w s ≤ 1 / 4 ∧ al s ≤ 1 := fun s h => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hS s ((le_max_left _ _).trans h)
    exact ⟨S1.trans h, h1, h2, by simp only [thin]; linarith, h4⟩
  generalize max S₀ 1 = S at S1 big
  let N : ℝ → ℝ := fun s => Real.sqrt (Holds.size w (fun s => level w C s (f s)) (lrate w C f v) s)
  have R := lifted T.toFirm a hf
  have nf : ∀ s, 0 < s → HasCompactSupport (f s) := fun s h => (a.good h).1
  have nv : ∀ s, 0 < s → HasCompactSupport (v s) := fun s h => by
    obtain ⟨K, hK, z⟩ := a.near s s h
    exact bounded hK fun x hx => (z s ⟨le_rfl, le_rfl⟩ x hx).2.2.1
  have nρ : ∀ s, 0 < s → HasCompactSupport (ρ s) := fun s h => by
    obtain ⟨K, hK, z⟩ := a.near s s h
    exact bounded hK fun x hx => (z s ⟨le_rfl, le_rfl⟩ x hx).2.2.2
  have la : ∀ s, 0 < s → loss w s = al s * thin w s := fun s h => by
    have : s ^ (-(w.r + 3 + w.q)) = s ^ (-(1 + w.q)) * s ^ (-(w.r + 2)) := by rw [← Real.rpow_add h]; ring_nf
    simp only [loss, al, thin]; rw [this]; ring
  have al0 : ∀ s, 0 < s → 0 ≤ al s := fun s h => mul_nonneg (by positivity) (Real.rpow_nonneg h.le _)
  -- the rate and the disturbance as states
  have eV : ∀ s, 0 < s → pack (lrate w C f v s) = pack (high w C (v s)) + ((thin w s : ℝ) : ℂ) • pack (kin (v s)) - ((al s : ℝ) : ℂ) • (((thin w s : ℝ) : ℂ) • pack (kin (f s))) := fun s h => by
    ext x
    rw [(R.good h).2.2.1, ← level_pack T.toFirm (hv.slice h) (nv s h), sub_at, smul_at, smul_at, pack_at (level_top T.toFirm (hv.slice h)).continuous (level_bounded (nv s h)), pack_at (kin_cont (hf.two h)) (kin_bounded (nf s h)), lrate, la s h]
    push_cast; module
  have eσ : ∀ s, 0 < s → pack (lrest w C f v ρ s) = pack (level w C s (ρ s)) + ((2 * al s : ℝ) : ℂ) • (((thin w s : ℝ) : ℂ) • pack (kin (v s))) - ((be s : ℝ) : ℂ) • (((thin w s : ℝ) : ℂ) • pack (kin (f s))) := fun s h => by
    ext x
    rw [(R.good h).2.2.2.1, sub_at, add_at, smul_at, smul_at, smul_at, smul_at, pack_at (level_top T.toFirm (hρ.slice h)).continuous (level_bounded (nρ s h)), pack_at (kin_cont (hf.two h)) (kin_bounded (nf s h)),
      pack_at (kin_cont (hv.two h)) (kin_bounded (nv s h)), lrest, la s h]
    simp only [be]; push_cast; module
  have basic : ∀ s, S ≤ s → ‖pack (lrate w C f v s)‖ ≤ N s ∧ ‖pack (level w C s (f s))‖ ≤ 2 * N s ∧ ‖((thin w s : ℝ) : ℂ) • pack (kin (f s))‖ ≤ 2 * N s := fun s h => by
    obtain ⟨s1, dip, -, th, -⟩ := big s h
    have s0 : 0 < s := by linarith
    have l := Holds.size_low R s0 dip
    have e2 := Holds.norm_le_size R s0 dip
    refine ⟨Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (by positivity)).trans l), e2, ?_⟩
    exact (parts T s0 th (hf.slice s0) (nf s s0)).2.1.trans e2
  let A' := 2 * A + 2 * (w.r + 2) * (18 * (g * w.c) + ((w.r + 2) / w.k) ^ 2) + 2 * ((w.r + 3 + w.q) * (w.r + 2) / w.k)
  have q0 : 0 ≤ w.q := by linarith
  have A1 : 0 ≤ A' := by simp only [A']; positivity
  have key : ∀ t, S ≤ t → N t ≤ Real.exp (A' / (m - 1) + 1 / 2) * N S := fun t ht => by
    have := Work.bound R (A := A') (m := m) (μ := fun _ => 0) (R := fun _ => 0) m1 A1 S1 (fun s h => (big s h).2.1) ht (fun s hs => ?_) (fun _ _ => le_rfl) fun s _ => hasDerivAt_const s 0
    · simpa only [sub_zero, add_zero] using this
    · obtain ⟨s1, dip, lv, th, a1⟩ := big s hs.1
      have s0 : 0 < s := by linarith
      obtain ⟨b1, b2, b3⟩ := basic s hs.1
      have p0 := (pace_pos (w := w) s0).le
      have P : ∀ p : ℝ, 0 < s ^ p := fun p => Real.rpow_pos_of_pos s0 p
      have pv := parts T s0 th (hv.slice s0) (nv s s0)
      rw [level_pack T.toFirm (hv.slice s0) (nv s s0)] at pv
      have z0 : 0 ≤ Holds.size w (fun s => level w C s (f s)) (lrate w C f v) s := le_trans (by positivity) (Holds.size_low R s0 dip)
      have be0 : 0 ≤ be s := by have := al0 s s0; have := pace_pos (w := w) s0; simp only [be]; positivity
      have wk := worked (R := pack (level w C s (ρ s))) (A := A * s ^ (-m)) p0 (al0 s s0) a1 be0 (mul_nonneg g0 (thin0 s0)) (Real.sqrt_nonneg _) (by rw [← eV s s0]; exact b1) b3 pv.1 pv.2.2
        (lv.trans (by have := mul_le_mul_of_nonneg_left b2 (mul_nonneg A0 (P (-m)).le); linarith))
      rw [← eV s s0, ← eσ s s0, Real.sq_sqrt z0] at wk
      rw [mul_zero, zero_mul, add_zero]
      refine wk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ two_pos.le) z0)
      -- the powers
      have pa : w.pace s * al s = (w.r + 2) * s ^ (-1 : ℝ) := by
        have : s ^ (-1 : ℝ) = s ^ w.q * s ^ (-(1 + w.q)) := by rw [← Real.rpow_add s0]; ring_nf
        simp only [World.pace, al]; rw [this]; field_simp
      have pb : w.pace s * be s = (w.r + 3 + w.q) * (w.r + 2) / w.k * s ^ (-(2 + w.q)) := by
        have hp := (pace_pos (w := w) s0).ne'
        have : s ^ (-(2 + w.q)) = s ^ (-(1 + w.q)) / s := by rw [← Real.rpow_sub_one s0.ne']; ring_nf
        simp only [be]; rw [this]; field_simp; simp only [al]; field_simp
      have x1 : s ^ (-1 : ℝ) * s ^ (-(w.r + 2)) ≤ s ^ (-m) := by rw [← Real.rpow_add s0]; exact less s1 (by have := Q.top; have := w.slow; linarith)
      have x2 : s ^ (-1 : ℝ) * (s ^ (-(1 + w.q))) ^ 2 ≤ s ^ (-m) := by rw [sq, ← Real.rpow_add s0, ← Real.rpow_add s0]; exact less s1 (by have := Q.top; linarith)
      have x3 : s ^ (-(2 + w.q)) ≤ s ^ (-m) := less s1 (by have := Q.top; linarith)
      rw [pa, pb]
      have y1 := mul_le_mul_of_nonneg_left x1 (by positivity : 0 ≤ 2 * (w.r + 2) * (18 * (g * w.c)))
      have y2 := mul_le_mul_of_nonneg_left x2 (by positivity : 0 ≤ 2 * (w.r + 2) * ((w.r + 2) / w.k) ^ 2)
      have y3 := mul_le_mul_of_nonneg_left x3 (by positivity : 0 ≤ 2 * ((w.r + 3 + w.q) * (w.r + 2) / w.k))
      calc _ = 2 * A * s ^ (-m) + 2 * (w.r + 2) * (18 * (g * w.c)) * (s ^ (-1 : ℝ) * s ^ (-(w.r + 2))) + 2 * (w.r + 2) * ((w.r + 2) / w.k) ^ 2 * (s ^ (-1 : ℝ) * (s ^ (-(1 + w.q))) ^ 2) +
            2 * ((w.r + 3 + w.q) * (w.r + 2) / w.k) * s ^ (-(2 + w.q)) := by simp only [thin, al, g]; ring
        _ ≤ 2 * A * s ^ (-m) + 2 * (w.r + 2) * (18 * (g * w.c)) * s ^ (-m) + 2 * (w.r + 2) * ((w.r + 2) / w.k) ^ 2 * s ^ (-m) + 2 * ((w.r + 3 + w.q) * (w.r + 2) / w.k) * s ^ (-m) := by linarith
        _ = A' * s ^ (-m) := by simp only [A']; ring
  have N0 : 0 ≤ Real.exp (A' / (m - 1) + 1 / 2) * N S := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  generalize Real.exp (A' / (m - 1) + 1 / 2) * N S = M at key N0
  refine ⟨S, 6 * M, S1, by linarith, fun s h => ?_⟩
  obtain ⟨s1, dip, -, th, a1⟩ := big s h
  have s0 : 0 < s := by linarith
  obtain ⟨b1, b2, b3⟩ := basic s h
  have kN := key s h
  have root : ∀ {x y : ℝ}, 0 ≤ y → x ^ 2 ≤ 2 * y ^ 2 → x ≤ 2 * y := fun {x y} y0 h => by nlinarith [sq_nonneg (x - 2 * y)]
  have pf := parts T s0 th (hf.slice s0) (nf s s0)
  have pv := parts T s0 th (hv.slice s0) (nv s s0)
  have lv : ‖pack (level w C s (v s))‖ ≤ 3 * M := by
    have : pack (level w C s (v s)) = pack (lrate w C f v s) + ((al s : ℝ) : ℂ) • (((thin w s : ℝ) : ℂ) • pack (kin (f s))) := by rw [eV s s0, level_pack T.toFirm (hv.slice s0) (nv s s0)]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_real, Real.norm_of_nonneg (al0 s s0)]
    have := mul_le_mul a1 b3 (norm_nonneg _) zero_le_one
    linarith
  exact ⟨(root (norm_nonneg _) pf.2.2).trans (by linarith), (root (norm_nonneg _) pv.2.2).trans (by linarith), b3.trans (by linarith)⟩

#print axioms all_smooth
#print axioms lifted
#print axioms worked
#print axioms stands
end Stands
