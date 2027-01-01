import Weigh

/- How far a solution can spread to large amplitudes of the waves. -/
namespace Spread
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Fixed Smooth Level Stands Slopes Undress Weigh
open scoped ContDiff

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {f v ρ : ℝ → Shape n → V}

/-! ## Norms from bounds at each amplitude -/

/-- The size of a state at each amplitude, as a state. -/
noncomputable def mag (G : States n V) : States n ℂ :=
  ⟨fun x => ((‖G x‖ : ℝ) : ℂ), continuous_ofReal.comp G.2.1.norm, G.2.2.mono fun x hx => by
    rw [Function.mem_support] at hx ⊢; intro z; exact hx (by rw [show G.1 x = 0 from z, norm_zero, ofReal_zero])⟩

theorem mag_at (G : States n V) (x : Shape n) : mag G x = ((‖G x‖ : ℝ) : ℂ) := rfl

theorem mag_norm (G : States n V) : ‖mag G‖ = ‖G‖ := by
  have : ‖mag G‖ ^ 2 = ‖G‖ ^ 2 := by
    rw [norm_is, norm_is]; exact integral_congr_ae (Eventually.of_forall fun x => by simp only; rw [mag_at, norm_real, norm_norm])
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

theorem sum_at {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {ι : Type*} (t : Finset ι) (F : ι → States n W) (x : Shape n) : (∑ j ∈ t, F j) x = ∑ j ∈ t, F j x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t h ih => rw [Finset.sum_insert h, Finset.sum_insert h, add_at, ih]

/-- A bound at each amplitude by several states is a bound for the norms. -/
theorem cover {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {ι : Type*} (t : Finset ι) {F : States n W} {G : ι → States n V} {c : ι → ℝ} (c0 : ∀ i ∈ t, 0 ≤ c i)
    (h : ∀ x, ‖F x‖ ≤ ∑ i ∈ t, c i * ‖G i x‖) : ‖F‖ ≤ ∑ i ∈ t, c i * ‖G i‖ := by
  have k : ‖mag F‖ ≤ ‖∑ i ∈ t, ((c i : ℝ) : ℂ) • mag (G i)‖ := norm_mono fun x => by
    have e : (∑ i ∈ t, ((c i : ℝ) : ℂ) • mag (G i)) x = ((∑ i ∈ t, c i * ‖G i x‖ : ℝ) : ℂ) := by
      rw [sum_at, ofReal_sum]; exact Finset.sum_congr rfl fun i _ => by rw [smul_at, mag_at, smul_eq_mul, ofReal_mul]
    rw [e, mag_at, norm_real, norm_real, norm_norm]
    exact (h x).trans (le_abs_self _)
  rw [mag_norm] at k
  refine k.trans ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)))
  rw [norm_smul, norm_real, Real.norm_of_nonneg (c0 i hi), mag_norm]

/-- The same for one state. -/
theorem cover_one {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {F : States n W} {G : States n V} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ x, ‖F x‖ ≤ c * ‖G x‖) : ‖F‖ ≤ c * ‖G‖ := by
  have := cover (Finset.univ : Finset (Fin 1)) (F := F) (G := fun _ => G) (c := fun _ => c) (fun _ _ => c0) (by simpa using h)
  simpa using this

/-! ## What else acts, at each amplitude -/

/-- **What else acts is mild**: at each amplitude of the waves it is small
    against the solution there, and it thins out. -/
structure Mild (w : World n V) (f ρ : ℝ → Shape n → V) (A m : ℝ) : Prop where
  A0 : 0 ≤ A
  one : 1 < m
  top : m ≤ w.q + 2
  here : ∀ s, 1 ≤ s → ∀ x, w.pace s * ‖ρ s x‖ ≤ A * s ^ (-m) * ‖f s x‖
  slope : ∀ s, 1 ≤ s → ∀ j x, w.pace s * ‖dir (axis j) (ρ s) x‖ ≤ A * s ^ (-m) * (‖dir (axis j) (f s) x‖ + ‖f s x‖)
  bend : ∀ s, 1 ≤ s → ∀ x, w.pace s * ‖kin (ρ s) x‖ ≤ A * s ^ (-m) * (‖kin (f s) x‖ + ∑ j, ‖dir (axis j) (f s) x‖ + ‖f s x‖)

/-! ## Growth at a given rate -/

/-- The size counts the kinetic energy too. -/
theorem size_more (a : w.Runs f v ρ) {s : ℝ} (h : 0 < s) (d : Holds.dip w s ≤ 1 / 2) :
    ‖pack (v s)‖ ^ 2 + 1 / 2 * ‖pack (f s)‖ ^ 2 + w.b₁ s * (inner ℂ (pack (f s)) (pack (kin (f s)))).re ≤ Holds.size w f v s := by
  have cf := (a.good h).1
  have c := (a.smooth s h).continuous
  obtain ⟨-, p2, p3⟩ := Holds.b_pos (w := w) h
  have l2 := mul_le_mul_of_nonneg_left (Holds.shaped_low (w := w) c cf) p2
  have l3 := mul_le_mul_of_nonneg_left (Holds.heavy_low (w := w) c cf) p3
  have := mul_le_mul_of_nonneg_right d (sq_nonneg ‖pack (f s)‖)
  simp only [Holds.dip] at this
  simp only [Holds.size, Stays.total, Holds.load]
  linarith

/-- **A solution grows at most like a power of the size of the universe**, if the
    disturbance does at most the work 2 g/s per size, up to parts that die out. -/
theorem grows (a : w.Runs f v ρ) {A g m S t Z : ℝ} (m1 : 1 < m) (A0 : 0 ≤ A) (g0 : 0 ≤ g) (Z0 : 0 ≤ Z) (S1 : 1 ≤ S) (d : ∀ s, S ≤ s → Holds.dip w s ≤ 1 / 2) (St : S ≤ t)
    (hr : ∀ s ∈ Set.Icc S t, -(2 * w.pace s * (inner ℂ (pack (v s)) (pack (ρ s))).re) ≤ 2 * (g / s + A * s ^ (-m)) * (Holds.size w f v s + Z)) :
    Holds.size w f v t + Z ≤ Real.exp (2 * (A / (m - 1) + 1 / 2)) * (Holds.size w f v S + Z) * t ^ (2 * g) := by
  have m0 : 0 < m - 1 := by linarith
  have q1 := w.q1
  have rq := Holds.rq (w := w)
  have pos : ∀ s ∈ Set.Icc S t, 0 < s := fun s h => by linarith [h.1]
  choose! N' dN hN using fun s (h : 0 < s) => Holds.load_moves a h
  let ℓ : ℝ → ℝ := fun s => w.low * ((2 * w.q - w.r) * w.b₂ s / s) + ‖w.H‖ * (2 * w.q * w.b₃ s / s)
  let L : ℝ → ℝ := fun s => g * Real.log s + A / (1 - m) * s ^ (1 - m) - Holds.dip w s
  have pr : ∀ (C s : ℝ), 0 < s → HasDerivAt (fun s => C / (1 - m) * s ^ (1 - m)) (C * s ^ (-m)) s := fun C s h => by
    refine ((power (1 - m) h).const_mul (C / (1 - m))).congr_deriv ?_
    have : 1 - m ≠ 0 := by linarith
    rw [show 1 - m - 1 = -m by ring]; field_simp
  have tot : ∀ s, Stays.total (fun s => pack (f s)) (fun s => pack (v s)) (fun s => Holds.load w f s + Z) s = Holds.size w f v s + Z := fun s => by
    simp only [Holds.size, Stays.total]; ring
  have key := Work.works (x := fun s => pack (f s)) (y := fun s => pack (v s)) (z := fun s => pack (w.push f s)) (r := fun s => pack (ρ s)) (N := fun s => Holds.load w f s + Z) (N' := N')
    (κ := fun s => g / s + A * s ^ (-m)) (μ := fun _ => 0) (ℓ := ℓ) (L := L) (R := fun _ => 0) St
    (fun s h => a.moves₁ (pos s h)) (fun s h => a.moves₂ (pos s h)) (fun s h => (dN s (pos s h)).add_const Z) (fun s h => hN s (pos s h))
    (fun s h => by
      have l := Holds.load_low a (pos s h)
      have := mul_le_mul_of_nonneg_right (d s h.1) (sq_nonneg ‖pack (f s)‖)
      simp only; linarith)
    (fun s h => by rw [tot, mul_zero, zero_mul, add_zero]; exact hr s h)
    (fun s h => add_nonneg (div_nonneg g0 (pos s h).le) (mul_nonneg A0 (Real.rpow_nonneg (pos s h).le _))) (fun _ _ => le_rfl)
    (fun s h => by
      obtain ⟨-, p2, p3⟩ := Holds.b_pos (w := w) (pos s h)
      have := w.low0
      have s0 := pos s h
      exact add_nonneg (mul_nonneg w.low0 (div_nonneg (mul_nonneg (by linarith) p2) s0.le)) (mul_nonneg (norm_nonneg _) (div_nonneg (mul_nonneg (by linarith) p3) s0.le)))
    (fun s h => by
      have s0 := pos s h
      have d2 : HasDerivAt w.b₂ ((w.r - 2 * w.q) * w.b₂ s / s) s := Holds.fall s0
      have d3 : HasDerivAt w.b₃ (-2 * w.q * w.b₃ s / s) s := Holds.fall s0
      refine ((((Real.hasDerivAt_log s0.ne').const_mul g).add (pr A s s0)).sub ((d2.const_mul w.low).add (d3.const_mul ‖w.H‖))).congr_deriv ?_
      simp only [ℓ]; rw [div_eq_mul_inv g s]; ring)
    (fun s _ => hasDerivAt_const s 0)
  have t0 : 0 < t := by linarith
  have S0 : 0 < S := by linarith
  have P : ∀ s : ℝ, 0 < s → 0 < s ^ (1 - m) := fun s h => Real.rpow_pos_of_pos h _
  have small : S ^ (1 - m) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos S1 (by linarith)
  have neg : A / (1 - m) = -(A / (m - 1)) := by rw [show 1 - m = -(m - 1) by ring, div_neg]
  have dip0 : 0 ≤ Holds.dip w t := by
    obtain ⟨-, p2, p3⟩ := Holds.b_pos (w := w) t0
    exact add_nonneg (mul_nonneg w.low0 p2) (mul_nonneg (norm_nonneg _) p3)
  have Lt : L t - L S ≤ g * Real.log t + (A / (m - 1) + 1 / 2) := by
    have c0 : 0 ≤ A / (m - 1) := by positivity
    have := d S le_rfl
    have := mul_le_mul_of_nonneg_left small c0
    have := mul_nonneg c0 (P t t0).le
    have := mul_nonneg g0 (Real.log_nonneg S1)
    simp only [L]
    rw [neg]
    linarith
  simp only [tot, sub_self, add_zero] at key
  have nn : ∀ s, S ≤ s → 0 ≤ Holds.size w f v s + Z := fun s h => add_nonneg (le_trans (by positivity) (Holds.size_low a (by linarith) (d s h))) Z0
  have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (key.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr Lt) (Real.sqrt_nonneg _))) 2
  rw [Real.sq_sqrt (nn t St), mul_pow, Real.sq_sqrt (nn S le_rfl), ← Real.exp_nat_mul] at sq
  refine sq.trans (le_of_eq ?_)
  have e : Real.exp (((2 : ℕ) : ℝ) * (g * Real.log t + (A / (m - 1) + 1 / 2))) = Real.exp (2 * (A / (m - 1) + 1 / 2)) * t ^ (2 * g) := by
    rw [Real.rpow_def_of_pos t0, ← Real.exp_add]; congr 1; push_cast; ring
  rw [e]; ring

/-! ## Weights that grow exponentially with the amplitudes -/

theorem pace_b₁ {s : ℝ} (h : 0 < s) : w.pace s * w.b₁ s = w.c / w.k * s ^ (-(w.q + 2)) := by
  have k0 := w.k0
  have : s ^ (-(w.q + 2)) = s ^ w.q * s ^ (-2 * w.q - 2) := by rw [← Real.rpow_add h]; ring_nf
  simp only [World.pace, World.b₁]; rw [this]; field_simp

/-- The waves move with the speed √c per e-fold of the size. -/
theorem pace_root {s : ℝ} (h : 0 < s) : w.pace s * Real.sqrt (w.b₁ s) = Real.sqrt w.c / s := by
  have k0 := w.k0
  have : w.b₁ s = (Real.sqrt w.c / (s * (w.k * s ^ w.q))) ^ 2 := by
    rw [div_pow, Real.sq_sqrt w.c0, World.b₁]
    have e : s ^ (-2 * w.q - 2) = ((s ^ w.q) ^ 2 * s ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast (s ^ w.q), ← Real.rpow_mul h.le, ← Real.rpow_natCast s, ← Real.rpow_add h, ← Real.rpow_neg h.le]; congr 1; push_cast; ring
    rw [e]; field_simp
  have P : 0 < s ^ w.q := Real.rpow_pos_of_pos h _
  rw [this, Real.sqrt_sq (by positivity), World.pace]
  field_simp

/-- A solution with a weight, in the same universe. -/
theorem weighs (hU : ContDiff ℝ ∞ w.U) (a : w.Runs f v ρ) (hf : Sm f) {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) :
    w.Runs (fun s => put g (f s)) (fun s => put g (v s)) (leaked w g f ρ) :=
  weighed (w := w) (U := w.U) (low := w.low) (low0 := w.low0) (smooth := w.smooth) (above := w.above) hU a hf hg fun _ _ => rfl

theorem ok_all (hU : ContDiff ℝ ∞ w.U) (a : w.Runs f v ρ) (hf : Sm f) {s : ℝ} (h : 0 < s) : Ok (f s) ∧ Ok (v s) ∧ Ok (ρ s) := by
  obtain ⟨hv, hρ⟩ := all_smooth hU a hf
  obtain ⟨K, hK, z⟩ := a.near s s h
  exact ⟨⟨hf.slice h, (a.good h).1⟩, ⟨hv.slice h, bounded hK fun x hx => (z s ⟨le_rfl, le_rfl⟩ x hx).2.2.1⟩, ⟨hρ.slice h, bounded hK fun x hx => (z s ⟨le_rfl, le_rfl⟩ x hx).2.2.2⟩⟩

theorem leak_ok {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) {f : Shape n → V} (o : Ok f) : Ok (leak g f) := by
  have one : ∀ j, Ok fun x => (2 : ℂ) • put (tilt g (axis j)) (dir (axis j) f) x + put (tilt (tilt g (axis j)) (axis j)) f x := fun j =>
    ((put_ok (tilt_top hg _) (o.dir _)).smul 2).add (put_ok (tilt_top (tilt_top hg _) _) o)
  have all : ∀ t : Finset (Fin n), Ok fun x => ∑ j ∈ t, ((2 : ℂ) • put (tilt g (axis j)) (dir (axis j) f) x + put (tilt (tilt g (axis j)) (axis j)) f x) := fun t => by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using (o.smul 0)
    | insert a t h ih => simpa only [Finset.sum_insert h] using (one a).add ih
  exact all Finset.univ

theorem norm_put (g : Shape n → ℝ) (f : Shape n → V) (x : Shape n) : ‖put g f x‖ = |g x| * ‖f x‖ := by rw [put, norm_smul, norm_real, Real.norm_eq_abs]

/-- The work of a weight, in numbers. -/
theorem work_sum {q X Y D T J σ b E A P N κ I ck : ℝ} (q0 : 0 ≤ q) (x0 : 0 ≤ X) (y0 : 0 ≤ Y) (z0 : 0 ≤ D) (E0 : 0 ≤ E) (J0 : 0 ≤ J) (σ2 : σ ^ 2 = b) (A0 : 0 ≤ A) (κ0 : 0 ≤ κ) (c0 : 0 ≤ ck) (P0 : 0 ≤ P)
    (rt : q * σ = κ) (pb : q * b ≤ ck * P) (hρ : q * T ≤ A * P * Y) (dk : D ^ 2 ≤ E ^ 2 * J) (more : X ^ 2 + 1 / 2 * Y ^ 2 + b * J ≤ N) (cs : -I ≤ X * (T + b * (2 * D + E ^ 2 * Y))) :
    -(2 * q * I) ≤ 2 * (κ * E + (A + ck * E ^ 2) * P) * N := by
  have b1 : 0 ≤ b := by rw [← σ2]; positivity
  have D1 : D ≤ E * Real.sqrt J := by
    refine (sq_le_sq₀ z0 (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt J0]; exact dk
  have j2 := Real.sq_sqrt J0
  have j0 := Real.sqrt_nonneg J
  generalize Real.sqrt J = j at D1 j2 j0
  have bJ := mul_nonneg b1 J0
  have xy : X * Y ≤ N := by nlinarith [sq_nonneg (X - Y / 2), sq_nonneg X, sq_nonneg Y]
  have xj : 2 * (X * (σ * j)) ≤ N := by
    have : (σ * j) ^ 2 = b * J := by rw [mul_pow, σ2, j2]
    nlinarith [sq_nonneg (X - σ * j), sq_nonneg Y]
  have w1 : X * (q * T) ≤ A * P * N := by
    have h1 := mul_le_mul_of_nonneg_left hρ x0
    have h3 := mul_le_mul_of_nonneg_left xy (mul_nonneg A0 P0)
    linarith
  have w2 : 2 * (X * (q * b * D)) ≤ κ * E * N := by
    have h1 : q * b * D ≤ κ * E * (σ * j) := by
      refine (mul_le_mul_of_nonneg_left D1 (mul_nonneg q0 b1)).trans (le_of_eq ?_)
      rw [← rt, ← σ2]; ring
    have h3 := mul_le_mul_of_nonneg_left h1 x0
    have h4 := mul_le_mul_of_nonneg_left xj (mul_nonneg κ0 E0)
    linarith
  have w3 : X * (q * b * (E ^ 2 * Y)) ≤ ck * E ^ 2 * P * N := by
    have h2 := mul_le_mul pb xy (mul_nonneg x0 y0) (mul_nonneg c0 P0)
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg E)
    linarith
  have tot := mul_le_mul_of_nonneg_left cs (by linarith : 0 ≤ 2 * q)
  linarith

/-- **A solution spreads to large amplitudes at most with the speed of light.**
    With the weight exp (e·x) it grows at most like s^(√c ‖e‖). -/
theorem spreads (hU : ContDiff ℝ ∞ w.U) (a : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Mild w f ρ A m) (e : Shape n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s in atTop, ‖pack (put (expo e) (f s))‖ ^ 2 ≤ K * s ^ (2 * (Real.sqrt w.c * ‖e‖)) ∧ ‖pack (put (expo e) (v s))‖ ^ 2 ≤ K * s ^ (2 * (Real.sqrt w.c * ‖e‖)) := by
  have hg := expo_smooth e
  have R := weighs hU a hf hg
  have k0 := w.k0
  have c0 := w.c0
  have A0 := Q.A0
  obtain ⟨S₀, hS⟩ := eventually_atTop.mp (Holds.dip_small w)
  have d : ∀ s, max S₀ 1 ≤ s → Holds.dip w s ≤ 1 / 2 := fun s h => hS s ((le_max_left _ _).trans h)
  have S1 := le_max_right S₀ 1
  generalize max S₀ 1 = S at d S1
  let A' := A + w.c / w.k * ‖e‖ ^ 2
  have A1 : 0 ≤ A' := by simp only [A']; positivity
  have key : ∀ t, S ≤ t → Holds.size w (fun s => put (expo e) (f s)) (fun s => put (expo e) (v s)) t + 0 ≤ _ := fun t ht =>
    grows R (A := A') (g := Real.sqrt w.c * ‖e‖) (Z := 0) Q.one A1 (by positivity) le_rfl S1 d ht fun s hs => by
      have s1 : 1 ≤ s := S1.trans hs.1
      have s0 : 0 < s := by linarith
      have pc := pace_pos (w := w) s0
      obtain ⟨of, ov, or⟩ := ok_all hU a hf s0
      have P : 0 < s ^ (-m) := Real.rpow_pos_of_pos s0 _
      have more := size_more R s0 (d s hs.1)
      have oF := put_ok hg of
      have J0 := kin_pos (top_two oF.1) oF.2
      have dk := dir_le_kin e oF
      have b1 := (Holds.b_pos (w := w) s0).1
      simp only at more
      generalize hN : Holds.size w (fun s => put (expo e) (f s)) (fun s => put (expo e) (v s)) s = N at more ⊢
      -- the disturbance as a state
      have eρ : pack (leaked w (expo e) f ρ s) = pack (put (expo e) (ρ s)) + ((w.b₁ s : ℝ) : ℂ) • ((2 : ℂ) • pack (dir e (put (expo e) (f s))) - ((‖e‖ ^ 2 : ℝ) : ℂ) • pack (put (expo e) (f s))) := by
        ext x
        rw [(R.good s0).2.2.2.1, add_at, smul_at, sub_at, smul_at, smul_at, (put_ok hg or).at_, (oF.dir e).at_, oF.at_, leaked, expo_leak e of.1]
      have hρ : w.pace s * ‖pack (put (expo e) (ρ s))‖ ≤ A * s ^ (-m) * ‖pack (put (expo e) (f s))‖ := by
        have := cover_one (F := pack (put (expo e) (ρ s))) (G := pack (put (expo e) (f s))) (c := A * s ^ (-m) / w.pace s) (by positivity) fun x => by
          rw [(put_ok hg or).at_, oF.at_, norm_put, norm_put, div_mul_eq_mul_div, le_div_iff₀ pc]
          have := mul_le_mul_of_nonneg_left (Q.here s s1 x) (abs_nonneg (expo e x))
          linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ pc] at this
        linarith
      have up : ‖pack (leaked w (expo e) f ρ s)‖ ≤ ‖pack (put (expo e) (ρ s))‖ + w.b₁ s * (2 * ‖pack (dir e (put (expo e) (f s)))‖ + ‖e‖ ^ 2 * ‖pack (put (expo e) (f s))‖) := by
        rw [eρ]
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        rw [norm_smul, norm_real, Real.norm_of_nonneg b1]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (le_of_eq ?_)) b1
        rw [norm_smul, norm_smul, norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ‖e‖ ^ 2), show ‖(2 : ℂ)‖ = 2 by norm_num]
      have cs := (neg_le_abs _).trans ((abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (pack (put (expo e) (v s))) (pack (leaked w (expo e) f ρ s))))
      have x0 := norm_nonneg (pack (put (expo e) (v s)))
      have y0 := norm_nonneg (pack (put (expo e) (f s)))
      have z0 := norm_nonneg (pack (dir e (put (expo e) (f s))))
      have cs' := cs.trans (mul_le_mul_of_nonneg_left up x0)
      have rt := pace_root (w := w) s0
      have pb := pace_b₁ (w := w) s0
      have σ2 := Real.sq_sqrt b1
      have less' : s ^ (-(w.q + 2)) ≤ s ^ (-m) := less s1 (by linarith [Q.top])
      have wk := work_sum (P := s ^ (-m)) (q := w.pace s) (ck := w.c / w.k) (κ := Real.sqrt w.c / s) pc.le x0 y0 z0 (norm_nonneg e) J0 σ2 A0 (by positivity) (by positivity) P.le rt (by rw [pb]; exact mul_le_mul_of_nonneg_left less' (by positivity)) hρ dk more cs'
      rw [add_zero]
      refine wk.trans (le_of_eq ?_)
      simp only [A']; ring
  simp only [add_zero] at key
  have z : 0 ≤ Holds.size w (fun s => put (expo e) (f s)) (fun s => put (expo e) (v s)) S := le_trans (by positivity) (Holds.size_low R (by linarith) (d S le_rfl))
  refine ⟨2 * (Real.exp (2 * (A' / (m - 1) + 1 / 2)) * Holds.size w (fun s => put (expo e) (f s)) (fun s => put (expo e) (v s)) S), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop S] with s hs
  have l := Holds.size_low R (by linarith : 0 < s) (d s hs)
  have k := key s hs
  simp only at l
  constructor <;> nlinarith [sq_nonneg ‖pack (put (expo e) (f s))‖, sq_nonneg ‖pack (put (expo e) (v s))‖]

#print axioms cover
#print axioms grows
#print axioms spreads
end Spread
