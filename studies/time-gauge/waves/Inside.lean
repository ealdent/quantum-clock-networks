import Local

/- The part of a solution inside a fixed amplitude settles. -/
namespace Inside
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Fixed Smooth Level Stands Slopes Undress Weigh Spread Cutoff Tight Local
open scoped ContDiff

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {f v ρ : ℝ → Shape n → V}

/-- The energy of the shape, cut off far outside the amplitude R. -/
noncomputable def held (w : World n V) (R : ℝ) (x : Shape n) : ℝ := cut (2 * R) x * w.U x

theorem held_low (R : ℝ) (x : Shape n) : -w.low ≤ held w R x := by
  obtain ⟨c0, c1⟩ := cut_range (2 * R) x
  have := mul_le_mul_of_nonneg_left (w.above x) c0
  have := mul_le_mul_of_nonneg_right c1 w.low0
  simp only [held]; linarith

theorem held_smooth (hU : ContDiff ℝ ∞ w.U) (R : ℝ) : ContDiff ℝ ∞ (held w R) := (cut_smooth _).mul hU

/-- The same universe, but with the shape energy cut off. -/
noncomputable def near (w : World n V) (hU : ContDiff ℝ ∞ w.U) (R : ℝ) : World n V :=
  other w (U := held w R) w.low0 ((held_smooth hU R).of_le (WithTop.coe_le_coe.mpr le_top)) (held_low R)

theorem held_same {R : ℝ} (R0 : 0 < R) {x : Shape n} (h : cut R x ≠ 0) : held w R x = w.U x := by rw [held, cut_wide R0 h, one_mul]

theorem held_bounded {R : ℝ} (R0 : 0 < R) : HasCompactSupport (held w R) := (cut_bounded (by linarith : 0 < 2 * R)).mul_right

/-- With the cutoff the energy of the shape is tame. -/
theorem near_tame (hU : ContDiff ℝ ∞ w.U) {R : ℝ} (R0 : 0 < R) : ∃ G : ℝ, Tame (near w hU R) (w.low + 1) G := by
  have hs := held_smooth hU R
  choose B p b using fun j : Fin n => fits_in (tilt_top hs (axis j)).continuous (tilt_bounded (held_bounded R0) (axis j))
  have G0 : 0 ≤ ∑ j, B j := Finset.sum_nonneg fun j _ => p j
  have one : ∀ x, 1 ≤ held w R x + (w.low + 1) := fun x => by linarith [held_low (w := w) R x]
  refine ⟨∑ j, B j, ⟨⟨hs, one⟩, G0, fun j x => (b j x).trans ((Finset.single_le_sum (f := B) (fun j _ => p j) (Finset.mem_univ j)).trans (le_mul_of_one_le_right G0 (one x)))⟩⟩

/-- A bound at each amplitude by two states. -/
theorem cover_two {F G H : States n V} {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (h : ∀ x, ‖F x‖ ≤ a * ‖G x‖ + b * ‖H x‖) : ‖F‖ ≤ a * ‖G‖ + b * ‖H‖ := by
  have := cover (Finset.univ : Finset (Fin 2)) (F := F) (G := ![G, H]) (c := ![a, b]) (fun i _ => by fin_cases i <;> simpa) (by simpa [Fin.sum_univ_two] using h)
  simpa [Fin.sum_univ_two] using this

/-- The slope of the disturbance inside, against the slope of the solution inside. -/
theorem inner_slope (hU : ContDiff ℝ ∞ w.U) (a : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Mild w f ρ A m) {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) {B : ℝ} (B0 : 0 ≤ B) {j : Fin n}
    (h : ∀ x, |g x| ≤ 1) (h' : ∀ x, |tilt g (axis j) x| ≤ B) {s : ℝ} (s1 : 1 ≤ s) :
    w.pace s * ‖pack (dir (axis j) (put g (ρ s)))‖ ≤ A * s ^ (-m) * (‖pack (dir (axis j) (put g (f s)))‖ + (1 + 2 * B) * ‖pack (f s)‖) := by
  have s0 : 0 < s := by linarith
  have pc := pace_pos (w := w) s0
  have A0 := Q.A0
  have P : 0 < s ^ (-m) := Real.rpow_pos_of_pos s0 _
  obtain ⟨of, -, or⟩ := ok_all hU a hf s0
  have := cover_two (F := pack (dir (axis j) (put g (ρ s)))) (G := pack (dir (axis j) (put g (f s)))) (H := pack (f s)) (a := A * s ^ (-m) / w.pace s) (b := A * s ^ (-m) / w.pace s * (1 + 2 * B)) (by positivity) (by positivity) fun x => by
    rw [((put_ok hg or).dir _).at_, ((put_ok hg of).dir _).at_, of.at_]
    have k : A * s ^ (-m) / w.pace s * ‖dir (axis j) (put g (f s)) x‖ + A * s ^ (-m) / w.pace s * (1 + 2 * B) * ‖f s x‖ = A * s ^ (-m) * (‖dir (axis j) (put g (f s)) x‖ + (1 + 2 * B) * ‖f s x‖) / w.pace s := by ring
    rw [k, le_div_iff₀ pc]
    have e1 := dir_put (real_one hg) (one_of or.1) (axis j) x
    have e2 := dir_put (real_one hg) (one_of of.1) (axis j) x
    have n1 : ‖dir (axis j) (put g (ρ s)) x‖ ≤ |g x| * ‖dir (axis j) (ρ s) x‖ + B * ‖ρ s x‖ := by
      rw [e1]; refine (norm_add_le _ _).trans ?_
      rw [norm_put, norm_put]; have := mul_le_mul_of_nonneg_right (h' x) (norm_nonneg (ρ s x)); linarith
    have n2 : |g x| * ‖dir (axis j) (f s) x‖ ≤ ‖dir (axis j) (put g (f s)) x‖ + B * ‖f s x‖ := by
      have : put g (dir (axis j) (f s)) x = dir (axis j) (put g (f s)) x - put (tilt g (axis j)) (f s) x := by rw [e2]; abel
      rw [← norm_put, this]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_put]; have := mul_le_mul_of_nonneg_right (h' x) (norm_nonneg (f s x)); linarith
    have q1 := mul_le_mul_of_nonneg_left (Q.slope s s1 j x) (abs_nonneg (g x))
    have q2 := mul_le_mul_of_nonneg_left (Q.here s s1 x) B0
    have q3 := mul_le_mul_of_nonneg_left (h x) (mul_nonneg (mul_nonneg A0 P.le) (norm_nonneg (f s x)))
    have q4 := mul_le_mul_of_nonneg_left n2 (mul_nonneg A0 P.le)
    have q5 := mul_le_mul_of_nonneg_left n1 pc.le
    linarith
  have k : A * s ^ (-m) / w.pace s * ‖pack (dir (axis j) (put g (f s)))‖ + A * s ^ (-m) / w.pace s * (1 + 2 * B) * ‖pack (f s)‖ = A * s ^ (-m) * (‖pack (dir (axis j) (put g (f s)))‖ + (1 + 2 * B) * ‖pack (f s)‖) / w.pace s := by ring
  rw [k, le_div_iff₀ pc] at this
  linarith

/-- What is known of a solution as a whole: it stays bounded, and its slopes and
    its kinetic energy grow at most at these rates. -/
structure Rough (w : World n V) (f v : ℝ → Shape n → V) (M ε s : ℝ) : Prop where
  s1 : 1 ≤ s
  f0 : ‖pack (f s)‖ ≤ M
  v0 : ‖pack (v s)‖ ≤ M
  slope : ∀ j, w.c * ‖pack (dir (axis j) (f s))‖ ≤ M * s ^ (w.r / 2 + 1 + ε)
  kin : w.c * ‖pack (kin (f s))‖ ≤ M * s ^ (w.r + 2 + ε)

theorem leaked_is (hU : ContDiff ℝ ∞ w.U) (a : w.Runs f v ρ) (hf : Sm f) {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) {s : ℝ} (s0 : 0 < s) :
    pack (leaked w g f ρ s) = pack (put g (ρ s)) + ((w.b₁ s : ℝ) : ℂ) • pack (leak g (f s)) ∧
      ∀ j, pack (dir (axis j) (leaked w g f ρ s)) = pack (dir (axis j) (put g (ρ s))) + ((w.b₁ s : ℝ) : ℂ) • pack (dir (axis j) (leak g (f s))) := by
  obtain ⟨of, -, or⟩ := ok_all hU a hf s0
  have o1 := put_ok hg or
  have o2 := leak_ok hg of
  have o : Ok (leaked w g f ρ s) := o1.add (o2.smul ((w.b₁ s : ℝ) : ℂ))
  constructor
  · ext x; rw [o.at_, add_at, smul_at, o1.at_, o2.at_, leaked]
  · intro j; ext x
    rw [(o.dir _).at_, add_at, smul_at, (o1.dir _).at_, (o2.dir _).at_]
    have := dir_add (one_of o1.1) (one_of (o2.smul ((w.b₁ s : ℝ) : ℂ)).1) (axis j) x
    rw [dir_scale (one_of o2.1)] at this
    exact this

/-- The three powers of the size that appear. -/
theorem flux {s X M σ B : ℝ} (s0 : 0 < s) (B0 : 0 ≤ B) (h : w.c * X ≤ M * s ^ σ) : w.pace s * (w.b₁ s * (B * X)) ≤ B / w.k * M * s ^ (σ - (w.q + 2)) := by
  have k0 := w.k0
  have P := Real.rpow_pos_of_pos s0 (-(w.q + 2))
  have e : s ^ (σ - (w.q + 2)) = s ^ (-(w.q + 2)) * s ^ σ := by rw [← Real.rpow_add s0]; ring_nf
  calc _ = (w.pace s * w.b₁ s) * (B * X) := by ring
    _ = B / w.k * s ^ (-(w.q + 2)) * (w.c * X) := by rw [pace_b₁ s0]; ring
    _ ≤ B / w.k * s ^ (-(w.q + 2)) * (M * s ^ σ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [e]; ring

/-- **What is known of a solution inside a fixed amplitude.** Its slopes grow
    hardly faster than those of the trial solution. -/
theorem inside (hU : ContDiff ℝ ∞ w.U) (a : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Mild w f ρ A m) {M ε : ℝ} (ε0 : 0 < ε) (ε1 : 2 * w.r + 1 + 2 * ε < 3 * w.q) (M0 : 0 ≤ M)
    (h : ∀ᶠ s in atTop, Rough w f v M ε s) {R : ℝ} (R0 : 0 < R) :
    ∃ S M' B m' : ℝ, Every.Known (near w hU R) (w.low + 1) (fun s => put (cut R) (f s)) (fun s => put (cut R) (v s)) (leaked w (cut R) f ρ) S M' B (w.r + 1 - w.q + ε) m' := by
  have hg := cut_smooth (n := n) R
  have k0 := w.k0
  have r0 := w.r0
  have c0 := w.c0
  have slow := w.slow
  have q1 := w.q1
  have A0 := Q.A0
  have m1 := Q.one
  have g1 : ∀ x : Shape n, |cut R x| ≤ 1 := fun x => by obtain ⟨u, u'⟩ := cut_range R x; rwa [abs_of_nonneg u]
  have hs := held_smooth hU R
  have RR : (near w hU R).Runs (fun s => put (cut R) (f s)) (fun s => put (cut R) (v s)) (leaked w (cut R) f ρ) := weighed hU a hf hg fun x hx => held_same R0 hx
  obtain ⟨Bl, Bl0, hBl⟩ := leak_le (V := V) hg (cut_bounded R0)
  choose T pT bT using fun j : Fin n => fits_in (tilt_top hs (axis j)).continuous (tilt_bounded (held_bounded R0) (axis j))
  choose D pD bD using fun j : Fin n => fits_in (tilt_top hg (axis j)).continuous (tilt_bounded (cut_bounded R0) (axis j))
  obtain ⟨Bs, Bs0, hBs⟩ := fits_in hs.continuous (held_bounded R0)
  obtain ⟨S₀, hS⟩ := eventually_atTop.mp ((Holds.dip_small (near w hU R)).and h)
  have big : ∀ s, max S₀ 1 ≤ s → Holds.dip (near w hU R) s ≤ 1 / 2 ∧ Rough w f v M ε s := fun s h => hS s ((le_max_left _ _).trans h)
  have S1 := le_max_right S₀ 1
  generalize max S₀ 1 = S at big S1
  have smaller : ∀ {s}, S ≤ s → ‖pack (put (cut R) (f s))‖ ≤ M ∧ ‖pack (put (cut R) (v s))‖ ≤ M := fun {s} hs' => by
    obtain ⟨of, ov, -⟩ := ok_all hU a hf (by linarith : 0 < s)
    have r := (big s hs').2
    constructor
    · have := put_le hg zero_le_one g1 of; linarith [r.f0]
    · have := put_le hg zero_le_one g1 ov; linarith [r.v0]
  -- the slopes inside
  obtain ⟨β, hβ⟩ : ∃ β, β = w.r + 1 - w.q + ε := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; linarith
  have sl : ∀ j, ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ s, S ≤ s → ‖pack (dir (axis j) (put (cut R) (f s)))‖ ≤ M₁ * s ^ β ∧ ‖pack (dir (axis j) (put (cut R) (v s)))‖ ≤ M₁ * s ^ β := fun j => by
    have Rj := sloped (w := near w hU R) hs RR (put_sm hg hf) (axis j)
    refine driven Rj (A := A) (K := A * ((1 + 2 * D j) * M) + Bl / w.k * (M + w.c * M) + T j / w.k * M) (m := m) (β := β) m1 A0 (by have := pD j; have := pT j; positivity) β0 S1 (fun s hs => (big s hs).1) fun s hs' => ?_
    have s1 : 1 ≤ s := S1.trans hs'
    have s0 : 0 < s := by linarith
    have r := (big s hs').2
    have pc := pace_pos (w := w) s0
    have P : ∀ p : ℝ, 0 < s ^ p := fun p => Real.rpow_pos_of_pos s0 p
    obtain ⟨of, ov, or⟩ := ok_all hU a hf s0
    obtain ⟨-, b2, -⟩ := Holds.b_pos (w := w) s0
    have b1 := (Holds.b_pos (w := w) s0).1
    have oF := put_ok hg of
    have ol : Ok (leaked w (cut R) f ρ s) := (put_ok hg or).add ((leak_ok hg of).smul ((w.b₁ s : ℝ) : ℂ))
    have e : pack (drive (near w hU R) (axis j) (fun s => put (cut R) (f s)) (leaked w (cut R) f ρ) s) =
        pack (dir (axis j) (put (cut R) (ρ s))) + ((w.b₁ s : ℝ) : ℂ) • pack (dir (axis j) (leak (cut R) (f s))) + ((w.b₂ s : ℝ) : ℂ) • pack (put (tilt (held w R) (axis j)) (put (cut R) (f s))) := by
      rw [← (leaked_is hU a hf hg s0).2 j]
      ext x
      rw [(Rj.good s0).2.2.2.1, add_at, smul_at, (ol.dir _).at_, (put_ok (tilt_top hs _) oF).at_]
      rfl
    have up : ‖pack (drive (near w hU R) (axis j) (fun s => put (cut R) (f s)) (leaked w (cut R) f ρ) s)‖ ≤
        ‖pack (dir (axis j) (put (cut R) (ρ s)))‖ + w.b₁ s * ‖pack (dir (axis j) (leak (cut R) (f s)))‖ + w.b₂ s * ‖pack (put (tilt (held w R) (axis j)) (put (cut R) (f s)))‖ := by
      rw [e]; refine norm_add₃_le.trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, norm_real, norm_real, Real.norm_of_nonneg b1, Real.norm_of_nonneg b2]
    have x1 := inner_slope hU a hf Q hg (pD j) (j := j) g1 (bD j) s1
    have x2 := (hBl (f s) of).2 j
    have x3 := put_le (tilt_top hs (axis j)) (pT j) (bT j) oF
    -- the powers
    have y1 : s ^ (-m) ≤ s ^ (β - 1) := less s1 (by rw [hβ]; linarith)
    have y2 : s ^ (w.r - w.q) ≤ s ^ (β - 1) := less s1 (by rw [hβ]; linarith)
    have z2 : w.pace s * (w.b₁ s * ‖pack (dir (axis j) (leak (cut R) (f s)))‖) ≤ Bl / w.k * (M + w.c * M) * s ^ (β - 1) := by
      have h1 : w.c * (‖pack (kin (f s))‖ + ‖pack (f s)‖) ≤ (M + w.c * M) * s ^ (w.r + 2 + ε) := by
        have t1 : 1 ≤ s ^ (w.r + 2 + ε) := Real.one_le_rpow s1 (by linarith)
        have t2 := mul_le_mul_of_nonneg_left r.f0 c0
        have t3 := le_mul_of_one_le_right (mul_nonneg c0 M0) t1
        have := r.kin
        linarith
      have h2 := flux (w := w) s0 Bl0 h1
      rw [show w.r + 2 + ε - (w.q + 2) = β - 1 by rw [hβ]; ring] at h2
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x2 b1) pc.le).trans h2
    have z3 : w.pace s * (w.b₂ s * ‖pack (put (tilt (held w R) (axis j)) (put (cut R) (f s)))‖) ≤ T j / w.k * M * s ^ (β - 1) := by
      have pb : w.pace s * w.b₂ s = 1 / w.k * s ^ (w.r - w.q) := by
        have : s ^ (w.r - w.q) = s ^ w.q * s ^ (w.r - 2 * w.q) := by rw [← Real.rpow_add s0]; ring_nf
        simp only [World.pace, World.b₂]; rw [this]; field_simp
      have h1 := x3.trans (mul_le_mul_of_nonneg_left (smaller hs').1 (pT j))
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg pc.le b2)
      have h3 := mul_le_mul_of_nonneg_left y2 (by have := pT j; positivity : 0 ≤ T j / w.k * M)
      calc _ = w.pace s * w.b₂ s * ‖pack (put (tilt (held w R) (axis j)) (put (cut R) (f s)))‖ := by ring
        _ ≤ w.pace s * w.b₂ s * (T j * M) := h2
        _ = T j / w.k * M * s ^ (w.r - w.q) := by rw [pb]; ring
        _ ≤ _ := h3
    have z1 : A * s ^ (-m) * ((1 + 2 * D j) * ‖pack (f s)‖) ≤ A * ((1 + 2 * D j) * M) * s ^ (β - 1) := by
      have d0 := pD j
      have h1 := mul_le_mul y1 (mul_le_mul_of_nonneg_left r.f0 (by linarith : 0 ≤ 1 + 2 * D j)) (by positivity) (P _).le
      have := mul_le_mul_of_nonneg_left h1 A0
      linarith
    have h4 := mul_le_mul_of_nonneg_left up pc.le
    show w.pace s * _ ≤ _
    linarith
  choose M₁ p₁ hM₁ using sl
  have q₁ : 0 ≤ ∑ j, M₁ j := Finset.sum_nonneg fun j _ => p₁ j
  have one : ∀ x, 0 ≤ held w R x + (w.low + 1) := fun x => by linarith [held_low (w := w) R x]
  have L0 := w.low0
  obtain ⟨N, hN⟩ : ∃ N, N = (Bs + (w.low + 1)) * M + ∑ j, M₁ j := ⟨_, rfl⟩
  have N1 : 0 ≤ (Bs + (w.low + 1)) * M := by positivity
  obtain ⟨m', hm'⟩ : ∃ m', m' = min m (min (w.q + 2 - 2 * β) (w.q + 2 - (w.r / 2 + 1 + ε))) := ⟨_, rfl⟩
  have m2 : m' ≤ m := by rw [hm']; exact min_le_left _ _
  have m3 : m' ≤ w.q + 2 - 2 * β := by rw [hm']; exact (min_le_right _ _).trans (min_le_left _ _)
  have m4 : m' ≤ w.q + 2 - (w.r / 2 + 1 + ε) := by rw [hm']; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨S, N, A * M + Bl / w.k * (n * M + w.c * M), m', ⟨S1, by rw [hN]; linarith, by positivity, ?_, ?_, ?_, fun s hs' => ?_, fun s hs' => ?_, fun s hs' j => ?_, fun s hs' => ?_⟩⟩
  · rw [hm']; exact lt_min m1 (lt_min (by rw [hβ]; linarith) (by linarith))
  · show w.r + 1 - w.q ≤ _; linarith
  · show m' ≤ w.q + 2 - 2 * _; rw [← hβ]; exact m3
  · obtain ⟨of, ov, -⟩ := ok_all hU a hf (by linarith : 0 < s)
    exact ⟨put_ok hg of, put_ok hg ov⟩
  · obtain ⟨of, ov, -⟩ := ok_all hU a hf (by linarith : 0 < s)
    obtain ⟨G, TT⟩ := near_tame hU R0
    have hi : ∀ {h : Shape n → V}, Ok h → ‖pack h‖ ≤ M → ‖pack (high (near w hU R) (w.low + 1) h)‖ ≤ N := fun {h} o hM => by
      have := cover_one (F := pack (high (near w hU R) (w.low + 1) h)) (G := pack h) (c := Bs + (w.low + 1)) (by linarith) fun x => by
        rw [(o.high TT.toFirm).at_, o.at_, high, norm_smul, norm_real]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        show ‖held w R x + (w.low + 1)‖ ≤ _
        rw [Real.norm_of_nonneg (one x)]; linarith [le_abs_self (held w R x), hBs x]
      have k := mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ Bs + (w.low + 1))
      rw [hN]; linarith
    exact ⟨hi (put_ok hg of) (smaller hs').1, hi (put_ok hg ov) (smaller hs').2⟩
  · have := Finset.single_le_sum (f := M₁) (fun j _ => p₁ j) (Finset.mem_univ j)
    have P := Real.rpow_nonneg (by linarith : 0 ≤ s) β
    have k := mul_le_mul_of_nonneg_right (by rw [hN]; linarith : M₁ j ≤ N) P
    rw [← hβ]
    exact ⟨(hM₁ j s hs').1.trans k, (hM₁ j s hs').2.trans k⟩
  · have s1 : 1 ≤ s := S1.trans hs'
    have s0 : 0 < s := by linarith
    have r := (big s hs').2
    have pc := pace_pos (w := w) s0
    have b1 := (Holds.b_pos (w := w) s0).1
    have P : ∀ p : ℝ, 0 < s ^ p := fun p => Real.rpow_pos_of_pos s0 p
    obtain ⟨of, ov, or⟩ := ok_all hU a hf s0
    have x1 := plain hU a hf Q hg s1
    have x2 := (hBl (f s) of).1
    have up : ‖pack (leaked w (cut R) f ρ s)‖ ≤ ‖pack (put (cut R) (ρ s))‖ + w.b₁ s * ‖pack (leak (cut R) (f s))‖ := by
      rw [(leaked_is hU a hf hg s0).1]; refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_real, Real.norm_of_nonneg b1]
    have h1 : w.c * (∑ j, ‖pack (dir (axis j) (f s))‖ + ‖pack (f s)‖) ≤ (n * M + w.c * M) * s ^ (w.r / 2 + 1 + ε) := by
      have t1 : 1 ≤ s ^ (w.r / 2 + 1 + ε) := Real.one_le_rpow s1 (by linarith)
      have t2 := mul_le_mul_of_nonneg_left r.f0 c0
      have t3 := le_mul_of_one_le_right (mul_nonneg c0 M0) t1
      have t4 : ∑ j, w.c * ‖pack (dir (axis j) (f s))‖ ≤ n * (M * s ^ (w.r / 2 + 1 + ε)) := by
        refine (Finset.sum_le_sum fun j _ => r.slope j).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum] at t4
      linarith
    have h2 := flux (w := w) s0 Bl0 h1
    have y1 : s ^ (-m) ≤ s ^ (-m') := less s1 (by linarith)
    have y2 : s ^ (w.r / 2 + 1 + ε - (w.q + 2)) ≤ s ^ (-m') := less s1 (by linarith)
    have z1 : A * s ^ (-m) * ‖pack (put (cut R) (f s))‖ ≤ A * M * s ^ (-m') := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul y1 (smaller hs').1 (norm_nonneg _) (P _).le) A0
      linarith
    have z2 := mul_le_mul_of_nonneg_left y2 (by positivity : 0 ≤ Bl / w.k * (n * M + w.c * M))
    have z3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x2 b1) pc.le
    have z4 := mul_le_mul_of_nonneg_left up pc.le
    show w.pace s * _ ≤ _
    linarith

#print axioms near_tame
#print axioms inner_slope
#print axioms inside
end Inside
