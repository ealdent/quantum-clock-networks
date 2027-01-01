import Undress
import Lasts
import Mathlib.Analysis.Normed.Module.Completion

/- Every solution of the constraint comes close, as a whole, to waves with fixed
   amplitudes and matter that turns with one time. -/
namespace Every
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Shared Fixed Trial Smooth Level Stands Undress
open scoped ContDiff

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {C G : ℝ} {f v ρ : ℝ → Shape n → V}

/-- If a state changes little while the size doubles, and less and less, then the
    changes add up to something small. -/
theorem doubling {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {S K δ : ℝ} (S0 : 0 < S) (δ0 : 0 < δ) (K0 : 0 ≤ K) (h : ∀ a, S ≤ a → ∀ t ∈ Set.Icc a (2 * a), ‖g t - g a‖ ≤ K * a ^ (-δ)) :
    ∀ a, S ≤ a → ∀ t, a ≤ t → ‖g t - g a‖ ≤ K / (1 - 2 ^ (-δ)) * a ^ (-δ) := by
  have two : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have pos : (0 : ℝ) < 2 ^ (-δ) := Real.rpow_pos_of_pos two_pos _
  have d : 0 < 1 - (2 : ℝ) ^ (-δ) := by linarith
  have big : K ≤ K / (1 - 2 ^ (-δ)) := by rw [le_div_iff₀ d]; nlinarith
  have ind : ∀ k : ℕ, ∀ a, S ≤ a → ∀ t ∈ Set.Icc a (2 ^ k * a), ‖g t - g a‖ ≤ K / (1 - 2 ^ (-δ)) * a ^ (-δ) := fun k => by
    induction k with
    | zero => intro a ha t ht; have : t = a := le_antisymm (by simpa using ht.2) ht.1
              rw [this, sub_self, norm_zero]; have := Real.rpow_nonneg (by linarith : 0 ≤ a) (-δ); positivity
    | succ k ih =>
      intro a ha t ht
      have a0 : 0 < a := by linarith
      have P : 0 < a ^ (-δ) := Real.rpow_pos_of_pos a0 _
      by_cases c : t ≤ 2 * a
      · exact (h a ha t ⟨ht.1, c⟩).trans (mul_le_mul_of_nonneg_right big P.le)
      · push_neg at c
        have h1 := ih (2 * a) (by linarith) t ⟨c.le, by have := ht.2; rw [pow_succ] at this; linarith⟩
        have h2 := h a ha (2 * a) ⟨by linarith, le_rfl⟩
        rw [Real.mul_rpow two_pos.le a0.le] at h1
        calc ‖g t - g a‖ = ‖(g t - g (2 * a)) + (g (2 * a) - g a)‖ := by congr 1; abel
          _ ≤ K / (1 - 2 ^ (-δ)) * (2 ^ (-δ) * a ^ (-δ)) + K * a ^ (-δ) := (norm_add_le _ _).trans (add_le_add h1 h2)
          _ = _ := by field_simp; ring
  intro a ha t ht
  have a0 : 0 < a := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (t / a) one_lt_two
  exact ind k a ha t ⟨ht, by rw [div_lt_iff₀ a0] at hk; exact hk.le⟩

/-- What is known of every solution from some size on. -/
theorem facts (T : Tame w C G) (a : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Quiet w C f ρ A m) :
    ∃ S M : ℝ, 1 ≤ S ∧ 0 ≤ M ∧ ∀ s, S ≤ s → (Ok (f s) ∧ Ok (v s)) ∧ (‖pack (high w C (f s))‖ ≤ M ∧ ‖pack (high w C (v s))‖ ≤ M) ∧
      ∀ j, ‖pack (dir (axis j) (f s))‖ ≤ M * s ^ (w.r + 1 - w.q) ∧ ‖pack (dir (axis j) (v s))‖ ≤ M * s ^ (w.r + 1 - w.q) := by
  obtain ⟨S₁, M₁, S11, M10, h1⟩ := stands T a hf Q
  obtain ⟨S₂, M₂, S21, M20, h2⟩ := Slopes.slopes T a hf Q
  obtain ⟨hv, -⟩ := all_smooth T.smooth a hf
  refine ⟨max S₁ S₂, max M₁ M₂, S11.trans (le_max_left _ _), M10.trans (le_max_left _ _), fun s hs => ?_⟩
  have s1 := (le_max_left _ _).trans hs
  have s2 := (le_max_right _ _).trans hs
  have s0 : 0 < s := by linarith
  have P := Real.rpow_nonneg s0.le (w.r + 1 - w.q)
  obtain ⟨x1, x2, -⟩ := h1 s s1
  have ov : HasCompactSupport (v s) := by
    obtain ⟨X, hX, z⟩ := a.near s s s0
    exact bounded hX fun x hx => (z s ⟨le_rfl, le_rfl⟩ x hx).2.2.1
  refine ⟨⟨⟨hf.slice s0, (a.good s0).1⟩, ⟨hv.slice s0, ov⟩⟩, ⟨x1.trans (le_max_left _ _), x2.trans (le_max_left _ _)⟩, fun j => ?_⟩
  obtain ⟨y1, y2⟩ := h2 s s2 j
  have := mul_le_mul_of_nonneg_right (le_max_right M₁ M₂) P
  exact ⟨y1.trans this, y2.trans this⟩

/-- **What has to be known of a solution**, from the size S on: its energy stays
    below M, its slopes grow at most like s^β, and what disturbs it falls like
    s^(-m). -/
structure Known (w : World n V) (C : ℝ) (f v ρ : ℝ → Shape n → V) (S M B β m : ℝ) : Prop where
  S1 : 1 ≤ S
  M0 : 0 ≤ M
  B0 : 0 ≤ B
  one : 1 < m
  up : w.r + 1 - w.q ≤ β
  room : m ≤ w.q + 2 - 2 * β
  ok : ∀ s, S ≤ s → Ok (f s) ∧ Ok (v s)
  shape : ∀ s, S ≤ s → ‖pack (high w C (f s))‖ ≤ M ∧ ‖pack (high w C (v s))‖ ≤ M
  slope : ∀ s, S ≤ s → ∀ j, ‖pack (dir (axis j) (f s))‖ ≤ M * s ^ β ∧ ‖pack (dir (axis j) (v s))‖ ≤ M * s ^ β
  plain : ∀ s, S ≤ s → w.pace s * ‖pack (ρ s)‖ ≤ B * s ^ (-m)

/-- This is known of every solution if the energy of the waves is tame. -/
theorem known (T : Tame w C G) (a : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Quiet w C f ρ A m) (hm : m ≤ 3 * w.q - 2 * w.r) :
    ∃ S M B : ℝ, Known w C f v ρ S M B (w.r + 1 - w.q) m := by
  obtain ⟨S, M, S1, M0, F⟩ := facts T a hf Q
  refine ⟨S, M, A * M, S1, M0, mul_nonneg Q.A0 M0, Q.one, le_rfl, by linarith, fun s h => (F s h).1, fun s h => (F s h).2.1, fun s h => (F s h).2.2, fun s h => ?_⟩
  obtain ⟨⟨o1, -⟩, ⟨x1, -⟩, -⟩ := F s h
  exact (Q.plain s (S1.trans h)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((low_norm T.toFirm (top_two o1.1) o1.2).trans x1) Q.A0) (Real.rpow_nonneg (by linarith) _))

section one
variable {ε : ℝ} {s M : ℝ}

theorem grow_ok (of : Ok (f s)) (ov : Ok (v s)) : Ok (grow ε f v s) := (of.add (ov.smul (I * ε))).smul (1 / 2)

theorem mix (hε : ε * ε = 1) {X Y : States n V} (h1 : ‖X‖ ≤ M) (h2 : ‖Y‖ ≤ M) : ‖(1 / 2 : ℂ) • (X + (I * ε : ℂ) • Y)‖ ≤ M := by
  have := norm_add_le X ((I * ε : ℂ) • Y)
  rw [norm_smul, norm_sign hε, one_mul] at this
  rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith

theorem grow_high (T : Firm w C) (hε : ε * ε = 1) (of : Ok (f s)) (ov : Ok (v s)) (h1 : ‖pack (high w C (f s))‖ ≤ M) (h2 : ‖pack (high w C (v s))‖ ≤ M) :
    ‖pack (high w C (grow ε f v s))‖ ≤ M := by
  have e : pack (high w C (grow ε f v s)) = (1 / 2 : ℂ) • (pack (high w C (f s)) + (I * ε : ℂ) • pack (high w C (v s))) := by
    ext x; rw [((grow_ok of ov).high T).at_, smul_at, add_at, smul_at, (of.high T).at_, (ov.high T).at_]; simp only [high, grow]; module
  rw [e]; exact mix hε h1 h2

theorem grow_dir (hε : ε * ε = 1) (of : Ok (f s)) (ov : Ok (v s)) (e : Shape n) (h1 : ‖pack (dir e (f s))‖ ≤ M) (h2 : ‖pack (dir e (v s))‖ ≤ M) :
    ‖pack (dir e (grow ε f v s))‖ ≤ M := by
  have o1 := Slopes.one_of of.1
  have o2 := Slopes.one_of ov.1
  have k : ∀ x, dir e (grow ε f v s) x = (1 / 2 : ℂ) • (dir e (f s) x + (I * ε : ℂ) • dir e (v s) x) := fun x => by
    have := Slopes.dir_scale (o1.add (o2.const_smul (I * ε : ℂ))) (1 / 2 : ℂ) e x
    rw [Slopes.dir_add o1 (o2.const_smul (I * ε : ℂ)), Slopes.dir_scale o2] at this
    exact this
  have e : pack (dir e (grow ε f v s)) = (1 / 2 : ℂ) • (pack (dir e (f s)) + (I * ε : ℂ) • pack (dir e (v s))) := by
    ext x; rw [((grow_ok of ov).dir e).at_, smul_at, add_at, smul_at, (of.dir e).at_, (ov.dir e).at_, k]
  rw [e]; exact mix hε h1 h2

variable [CompleteSpace V]

theorem still_ok (T : Firm w C) (of : Ok (f s)) (ov : Ok (v s)) : Ok (still w ε f v s) := (grow_ok of ov).dress T _ _ _ _

/-- Dressing the still state gives back the growing part. -/
theorem back (f v : ℝ → Shape n → V) (ε s : ℝ) : wave w ε (still w ε f v s) s = grow ε f v s := dress_undo _ _ _ _ _ _ _

/-- The product with a trial solution, with all phases taken out. -/
theorem seen (T : Firm w C) {φ : Shape n → V} (oφ : Ok φ) (of : Ok (f s)) (ov : Ok (v s)) :
    inner ℂ (pack (wave w ε φ s)) (pack (grow ε f v s)) = inner ℂ (pack φ) (pack (still w ε f v s)) := by
  rw [← back (w := w) f v ε s, inner_is, inner_is]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  have o := still_ok (w := w) (ε := ε) T of ov
  have o1 : Ok (wave w ε φ s) := oφ.dress T _ _ _ _
  have o2 : Ok (wave w ε (still w ε f v s) s) := o.dress T _ _ _ _
  rw [o1.at_, o2.at_, oφ.at_, o.at_]
  exact inner_dress w.sym _ _ _ _ _ _ x

end one

variable [CompleteSpace V]

/-- The bounds on a solution carry over to its still state. -/
theorem still_bounds (T : Tame w C G) {ε s M β : ℝ} (hε : ε * ε = 1) (s1 : 1 ≤ s) (hβ : w.r + 1 - w.q ≤ β) (o1 : Ok (f s)) (o2 : Ok (v s))
    (x1 : ‖pack (high w C (f s))‖ ≤ M) (x2 : ‖pack (high w C (v s))‖ ≤ M)
    (x3 : ∀ j, ‖pack (dir (axis j) (f s))‖ ≤ M * s ^ β ∧ ‖pack (dir (axis j) (v s))‖ ≤ M * s ^ β) :
    ‖pack (high w C (still w ε f v s))‖ ≤ M ∧
      ∀ j, ‖pack (dir (axis j) (still w ε f v s))‖ ≤ M * (1 + 1 / (2 * w.k * (w.r + 1 - w.q)) * G) * s ^ β := by
  have s0 : 0 < s := by linarith
  have M0 := (norm_nonneg _).trans x1
  have o := still_ok (w := w) (ε := ε) T.toFirm o1 o2
  have g2 := grow_high T.toFirm hε o1 o2 x1 x2
  have k0 := w.k0
  have slow := w.slow
  have G0 := T.G0
  have pr : 0 < w.r + 1 - w.q := by linarith
  refine ⟨(high_same T.toFirm o (grow_ok (ε := ε) o1 o2) fun x => norm_dress w.sym _ _ _ _ _ x).le.trans g2, fun j => ?_⟩
  have y := dir_le T (grow_ok (ε := ε) o1 o2) hε (-phase w s) (-bend w s) (-Clock.time w.k w.q s) j
  refine y.trans ?_
  rw [abs_neg, bend_is s0]
  have g1 := grow_dir hε o1 o2 (axis j) (x3 j).1 (x3 j).2
  have P := Real.rpow_nonneg s0.le (w.r + 1 - w.q)
  have := mul_le_mul_of_nonneg_left g2 (by positivity : 0 ≤ 1 / (2 * w.k * (w.r + 1 - w.q)) * s ^ (w.r + 1 - w.q) * G)
  have k := mul_le_mul_of_nonneg_left (less s1 hβ) (by positivity : 0 ≤ 1 / (2 * w.k * (w.r + 1 - w.q)) * G * M)
  linarith

/-- The product of a solution with a trial solution, up to a small part, is the
    share of the two in each other. -/
theorem linked (T : Tame w C G) {ε s : ℝ} (hε : ε * ε = 1) (s0 : 0 < s) {φ : Shape n → V} (oφ : Ok φ) (o1 : Ok (f s)) (o2 : Ok (v s)) :
    inner ℂ (pack φ) (pack (still w ε f v s)) =
      1 / 2 * (I * ε * Holds.share (wave w ε φ) (rate w ε φ) f v s - inner ℂ (pack (Trial.lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s))) (pack (f s))) := by
  have ee : (I * ε : ℂ) * (I * ε) = -1 := unit hε
  have e := Lasts.rate_is (w := w) hε (top_two oφ.1) oφ.2 s0
  have g : pack (grow ε f v s) = (1 / 2 : ℂ) • (pack (f s) + (I * ε : ℂ) • pack (v s)) := by
    ext x; rw [(grow_ok o1 o2).at_, smul_at, add_at, smul_at, o1.at_, o2.at_]; rfl
  rw [← seen T.toFirm oφ o1 o2, g]
  simp only [Holds.share, Stays.cross]
  rw [e, inner_neg_left, inner_smul_left, inner_add_left, inner_smul_right, inner_add_right, inner_smul_right, map_mul, conj_I, conj_ofReal]
  linear_combination (1 / 2 : ℂ) * (inner ℂ (pack (wave w ε φ s)) (pack (f s)) + inner ℂ (pack (Trial.lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s))) (pack (f s))) * ee

/-- The small part. -/
theorem small (T : Tame w C G) {ε s m L M : ℝ} (s1 : 1 ≤ s) (hm : m ≤ 3 * w.q - 2 * w.r) {φ : Shape n → V} (oφ : Ok φ) (o1 : Ok (f s))
    (p1 : ‖pack (high w C φ)‖ ≤ L) (x1 : ‖pack (high w C (f s))‖ ≤ M) :
    ‖inner ℂ (pack (Trial.lift w (w.b₂ s / 2) (w.b₃ s / 2) (wave w ε φ s))) (pack (f s))‖ ≤ 1 / (2 * w.k ^ 2) * (1 + |C| + ‖w.H‖) * L * M * s ^ (1 - m) := by
  have s0 : 0 < s := by linarith
  have k0 := w.k0
  have slow := w.slow
  have H0 := norm_nonneg w.H
  have C0 := abs_nonneg C
  have L0 := (norm_nonneg _).trans p1
  have M0 := (norm_nonneg _).trans x1
  obtain ⟨-, b2, b3⟩ := Holds.b_pos (w := w) s0
  have b32 : w.b₃ s ≤ w.b₂ s := mul_le_mul_of_nonneg_left (less s1 (by linarith [w.r0])) (by positivity)
  have oW : Ok (wave w ε φ s) := oφ.dress T.toFirm _ _ _ _
  have y1 := lift_le T.toFirm oW (w.b₂ s / 2) (w.b₃ s / 2)
  rw [abs_of_nonneg (by linarith : 0 ≤ w.b₂ s / 2), abs_of_nonneg (by linarith : 0 ≤ w.b₃ s / 2), high_same T.toFirm oW oφ fun x => norm_dress w.sym _ _ _ _ _ x] at y1
  have y2 : w.b₂ s / 2 * (1 + |C|) + w.b₃ s / 2 * ‖w.H‖ ≤ w.b₂ s / 2 * (1 + |C| + ‖w.H‖) := by
    have := mul_le_mul_of_nonneg_right (by linarith : w.b₃ s / 2 ≤ w.b₂ s / 2) H0
    linarith
  have y3 := y1.trans (mul_le_mul y2 p1 (norm_nonneg _) (by positivity))
  have y4 : w.b₂ s ≤ 1 / w.k ^ 2 * s ^ (1 - m) := mul_le_mul_of_nonneg_left (less s1 (by linarith)) (by positivity)
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul y3 ((low_norm T.toFirm (top_two o1.1) o1.2).trans x1) (norm_nonneg _) (by positivity)).trans ?_)
  have := mul_le_mul_of_nonneg_right y4 (by positivity : 0 ≤ 1 / 2 * (1 + |C| + ‖w.H‖) * L * M)
  calc _ = w.b₂ s * (1 / 2 * (1 + |C| + ‖w.H‖) * L * M) := by ring
    _ ≤ _ := this
    _ = _ := by field_simp

omit [CompleteSpace V] in
/-- How the share of two solutions changes. -/
theorem turning {g u σ : ℝ → Shape n → V} (a : w.Runs f v ρ) (b : w.Runs g u σ) {s : ℝ} (s0 : 0 < s) :
    HasDerivAt (Holds.share g u f v) ((w.pace s : ℂ) * (inner ℂ (pack (σ s)) (pack (f s)) - inner ℂ (pack (g s)) (pack (ρ s)))) s :=
  @Stays.crossed (States n V) _ _ (fun s => pack (f s)) (fun s => pack (v s)) (fun s => pack (w.push f s)) (fun s => pack (ρ s))
    (fun s => pack (g s)) (fun s => pack (u s)) (fun s => pack (w.push g s)) (fun s => pack (σ s)) (w.pace s) s
    (a.moves₁ s0) (a.moves₂ s0) (b.moves₁ s0) (b.moves₂ s0) (Holds.push_sym a b s0)

/-- The share changes slowly. -/
theorem drifts (T : Tame w C G) (a : w.Runs f v ρ) {ε s B m L M β : ℝ} (hε : ε * ε = 1) (s1 : 1 ≤ s) (hβ : w.r + 1 - w.q ≤ β) (hm : m ≤ w.q + 2 - 2 * β) {φ : Shape n → V} (oφ : Ok φ) (o1 : Ok (f s))
    (M0 : 0 ≤ M) (p1 : ‖pack (high w C φ)‖ ≤ L) (p2 : ∀ j, ‖pack (dir (axis j) φ)‖ ≤ L * s ^ β)
    (x1 : ‖pack (high w C (f s))‖ ≤ M) (x2 : ∀ j, ‖pack (dir (axis j) (f s))‖ ≤ M * s ^ β) (pl : w.pace s * ‖pack (ρ s)‖ ≤ B * s ^ (-m)) :
    ∃ d : ℂ, HasDerivAt (Holds.share (wave w ε φ) (rate w ε φ) f v) d s ∧ ‖d‖ ≤ (lack w C G * M + B) * L * s ^ (-m) := by
  have s0 : 0 < s := by linarith
  have pc := Stands.pace_pos (w := w) s0
  have R := Trial.runs (w := w) hε (top_two oφ.1) oφ.2
  refine ⟨(w.pace s : ℂ) * (inner ℂ (pack (miss w ε φ s)) (pack (f s)) - inner ℂ (pack (wave w ε φ s)) (pack (ρ s))), turning a R s0, ?_⟩
  have y1 := missed T hε oφ o1 hβ hm s1 M0 p1 p2 x1 x2
  have y2 : w.pace s * ‖inner ℂ (pack (wave w ε φ s)) (pack (ρ s))‖ ≤ B * L * s ^ (-m) := by
    have z1 := norm_inner_le_norm (𝕜 := ℂ) (pack (wave w ε φ s)) (pack (ρ s))
    rw [Lasts.size_wave (w := w) hε (top_two oφ.1) oφ.2 s0] at z1
    have L0 := (norm_nonneg _).trans p1
    calc _ ≤ w.pace s * (‖pack φ‖ * ‖pack (ρ s)‖) := mul_le_mul_of_nonneg_left z1 pc.le
      _ = ‖pack φ‖ * (w.pace s * ‖pack (ρ s)‖) := by ring
      _ ≤ L * (B * s ^ (-m)) := mul_le_mul ((low_norm T.toFirm (top_two oφ.1) oφ.2).trans p1) pl (mul_nonneg pc.le (norm_nonneg _)) L0
      _ = _ := by ring
  rw [norm_mul, norm_real, Real.norm_of_nonneg pc.le]
  calc _ ≤ w.pace s * (‖inner ℂ (pack (miss w ε φ s)) (pack (f s))‖ + ‖inner ℂ (pack (wave w ε φ s)) (pack (ρ s))‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) pc.le
    _ ≤ _ := by linarith

/-- The product with the still state changes little while the size doubles. -/
theorem changes (T : Tame w C G) (a : w.Runs f v ρ) {ε b t S M B L β m : ℝ} (K : Known w C f v ρ S M B β m) (hε : ε * ε = 1) (Sb : S ≤ b) (ht : t ∈ Set.Icc b (2 * b))
    {φ : Shape n → V} (oφ : Ok φ) (p1 : ‖pack (high w C φ)‖ ≤ L) (p2 : ∀ σ ∈ Set.Icc b t, ∀ j, ‖pack (dir (axis j) φ)‖ ≤ L * σ ^ β) :
    ‖inner ℂ (pack φ) (pack (still w ε f v t)) - inner ℂ (pack φ) (pack (still w ε f v b))‖ ≤ (lack w C G * M + B + 1 / w.k ^ 2 * (1 + |C| + ‖w.H‖) * M) * L * b ^ (1 - m) := by
  have b1 := K.S1.trans Sb
  have b0 : 0 < b := by linarith
  have m1 := K.one
  have M0 := K.M0
  have B0 := K.B0
  have l0 := lack0 T
  have k0 := w.k0
  have H0 := norm_nonneg w.H
  have C0 := abs_nonneg C
  have L0 := (norm_nonneg _).trans p1
  have hm : m ≤ 3 * w.q - 2 * w.r := by have := K.up; have := K.room; linarith
  have mt : t ∈ Set.Icc b t := ⟨ht.1, le_rfl⟩
  have mb : b ∈ Set.Icc b t := ⟨le_rfl, ht.1⟩
  have up : ∀ σ ∈ Set.Icc b t, 1 ≤ σ ∧ S ≤ σ := fun σ hσ => ⟨b1.trans hσ.1, Sb.trans hσ.1⟩
  have Kn : 0 ≤ (lack w C G * M + B) * L := by positivity
  choose! d hd bd using fun σ (hσ : σ ∈ Set.Icc b t) => drifts T a hε (up σ hσ).1 K.up K.room oφ (K.ok σ (up σ hσ).2).1 M0 p1 (p2 σ hσ) (K.shape σ (up σ hσ).2).1 (fun j => (K.slope σ (up σ hσ).2 j).1) (K.plain σ (up σ hσ).2)
  have mv := (convex_Icc b t).norm_image_sub_le_of_norm_hasDerivWithin_le (fun σ hσ => (hd σ hσ).hasDerivWithinAt)
    (fun σ hσ => (bd σ hσ).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos b0 hσ.1 (by linarith : -m ≤ 0)) Kn)) mb mt
  have pw : b ^ (-m) * b = b ^ (1 - m) := by
    nth_rewrite 2 [← Real.rpow_one b]; rw [← Real.rpow_add b0]; ring_nf
  have Xb : ‖Holds.share (wave w ε φ) (rate w ε φ) f v t - Holds.share (wave w ε φ) (rate w ε φ) f v b‖ ≤ (lack w C G * M + B) * L * b ^ (1 - m) := by
    refine mv.trans ?_
    rw [Real.norm_of_nonneg (by linarith [ht.1]), ← pw]
    have := mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - b ≤ b) (mul_nonneg Kn (Real.rpow_nonneg b0.le (-m)))
    linarith
  have lb : ∀ σ ∈ Set.Icc b t, ‖inner ℂ (pack (Trial.lift w (w.b₂ σ / 2) (w.b₃ σ / 2) (wave w ε φ σ))) (pack (f σ))‖ ≤ 1 / (2 * w.k ^ 2) * (1 + |C| + ‖w.H‖) * L * M * b ^ (1 - m) := fun σ hσ =>
    (small T (up σ hσ).1 hm oφ (K.ok σ (up σ hσ).2).1 p1 (K.shape σ (up σ hσ).2).1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos b0 hσ.1 (by linarith)) (by positivity))
  rw [linked T hε (by linarith [ht.1]) oφ (K.ok t (up t mt).2).1 (K.ok t (up t mt).2).2, linked T hε b0 oφ (K.ok b (up b mb).2).1 (K.ok b (up b mb).2).2]
  have l1 := lb t mt
  have l2 := lb b mb
  revert Xb l1 l2
  generalize Holds.share (wave w ε φ) (rate w ε φ) f v t = X₁
  generalize Holds.share (wave w ε φ) (rate w ε φ) f v b = X₂
  generalize inner ℂ (pack (Trial.lift w (w.b₂ t / 2) (w.b₃ t / 2) (wave w ε φ t))) (pack (f t)) = l₁
  generalize inner ℂ (pack (Trial.lift w (w.b₂ b / 2) (w.b₃ b / 2) (wave w ε φ b))) (pack (f b)) = l₂
  intro Xb l1 l2
  have e : 1 / 2 * (I * ε * X₁ - l₁) - 1 / 2 * (I * ε * X₂ - l₂) = (1 / 2 : ℂ) * (I * ε * (X₁ - X₂) - (l₁ - l₂)) := by ring
  rw [e, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have n1 := norm_sub_le (I * ε * (X₁ - X₂)) (l₁ - l₂)
  rw [norm_mul, norm_sign hε, one_mul] at n1
  have n2 := norm_sub_le l₁ l₂
  have P := Real.rpow_nonneg b0.le (1 - m)
  have e2 : (lack w C G * M + B + 1 / w.k ^ 2 * (1 + |C| + ‖w.H‖) * M) * L * b ^ (1 - m) = (lack w C G * M + B) * L * b ^ (1 - m) + 2 * (1 / (2 * w.k ^ 2) * (1 + |C| + ‖w.H‖) * L * M * b ^ (1 - m)) := by field_simp
  have p3 : 0 ≤ (lack w C G * M + B) * L * b ^ (1 - m) := mul_nonneg Kn P
  have p4 : 0 ≤ 1 / (2 * w.k ^ 2) * (1 + |C| + ‖w.H‖) * L * M * b ^ (1 - m) := by positivity
  rw [e2]; linarith

/-- **While the size doubles, the still state changes little**: at most like
    b^(-(m-1)/2) from the size b on. -/
theorem step (T : Tame w C G) (a : w.Runs f v ρ) {S M B β m : ℝ} (K : Known w C f v ρ S M B β m) {ε : ℝ} (hε : ε * ε = 1) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ b, S ≤ b → ∀ t ∈ Set.Icc b (2 * b), ‖pack (still w ε f v t) - pack (still w ε f v b)‖ ≤ N * b ^ (-((m - 1) / 2)) := by
  have k0 := w.k0
  have M0 := K.M0
  have B0 := K.B0
  have G0 := T.G0
  have slow := w.slow
  have pr : 0 < w.r + 1 - w.q := by linarith
  have β0 : 0 ≤ β := pr.le.trans K.up
  have l0 := lack0 T
  have H0 := norm_nonneg w.H
  have C0 := abs_nonneg C
  obtain ⟨J, hJ⟩ : ∃ J, J = 1 + 1 / (2 * w.k * (w.r + 1 - w.q)) * G := ⟨_, rfl⟩
  have J1 : 1 ≤ J := by rw [hJ]; have : 0 ≤ 1 / (2 * w.k * (w.r + 1 - w.q)) * G := by positivity
                        linarith
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * M * J * 2 ^ β := ⟨_, rfl⟩
  have b1 : (1 : ℝ) ≤ 2 ^ β := Real.one_le_rpow one_le_two β0
  have L2 : 2 * M ≤ L := by
    rw [hL, mul_assoc]; exact le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le J1 b1)
  have L0 : 0 ≤ L := by linarith
  refine ⟨Real.sqrt ((lack w C G * M + B + 1 / w.k ^ 2 * (1 + |C| + ‖w.H‖) * M) * L), Real.sqrt_nonneg _, fun b hb t ht => ?_⟩
  have b1' := K.S1.trans hb
  have b0 : 0 < b := by linarith
  have t0 : 0 < t := by linarith [ht.1]
  have St : S ≤ t := hb.trans ht.1
  obtain ⟨o1, o2⟩ := K.ok t St
  obtain ⟨x1, x2⟩ := K.shape t St
  obtain ⟨o1', o2'⟩ := K.ok b hb
  obtain ⟨x1', x2'⟩ := K.shape b hb
  obtain ⟨u1, u2⟩ := still_bounds T hε (b1'.trans ht.1) K.up o1 o2 x1 x2 (K.slope t St)
  obtain ⟨u1', u2'⟩ := still_bounds T hε b1' K.up o1' o2' x1' x2' (K.slope b hb)
  rw [← hJ] at u2 u2'
  have q1 := still_ok (w := w) (ε := ε) T.toFirm o1 o2
  have q2 := still_ok (w := w) (ε := ε) T.toFirm o1' o2'
  have eφ := pack_sub q1 q2
  have oφ := q1.sub q2
  have p1 : ‖pack (high w C fun x => still w ε f v t x - still w ε f v b x)‖ ≤ L := by
    have : pack (high w C fun x => still w ε f v t x - still w ε f v b x) = pack (high w C (still w ε f v t)) - pack (high w C (still w ε f v b)) := by
      ext x; rw [(oφ.high T.toFirm).at_, sub_at, (q1.high T.toFirm).at_, (q2.high T.toFirm).at_]; simp only [high]; module
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have p2 : ∀ σ ∈ Set.Icc b t, ∀ j, ‖pack (dir (axis j) fun x => still w ε f v t x - still w ε f v b x)‖ ≤ L * σ ^ β := fun σ hσ j => by
    have e : pack (dir (axis j) fun x => still w ε f v t x - still w ε f v b x) = pack (dir (axis j) (still w ε f v t)) - pack (dir (axis j) (still w ε f v b)) := by
      ext x
      rw [(oφ.dir _).at_, sub_at, (q1.dir _).at_, (q2.dir _).at_]
      show fderiv ℝ (still w ε f v t - still w ε f v b) x _ = _
      rw [fderiv_sub (q1.1.differentiable (by simp) x) (q2.1.differentiable (by simp) x)]; rfl
    have σ0 : 0 < σ := by linarith [hσ.1]
    have y1 : t ^ β ≤ 2 ^ β * σ ^ β := by
      rw [← Real.mul_rpow two_pos.le σ0.le]
      exact Real.rpow_le_rpow t0.le (by linarith [ht.2, hσ.1]) β0
    have y2 : b ^ β ≤ 2 ^ β * σ ^ β := by
      rw [← Real.mul_rpow two_pos.le σ0.le]
      exact Real.rpow_le_rpow b0.le (by linarith [hσ.1]) β0
    have c0 : 0 ≤ M * J := by positivity
    rw [e]
    calc _ ≤ M * J * t ^ β + M * J * b ^ β := (norm_sub_le _ _).trans (add_le_add (u2 j) (u2' j))
      _ ≤ M * J * (2 ^ β * σ ^ β) + M * J * (2 ^ β * σ ^ β) := add_le_add (mul_le_mul_of_nonneg_left y1 c0) (mul_le_mul_of_nonneg_left y2 c0)
      _ = _ := by rw [hL]; ring
  have ch := changes T a K hε hb ht oφ p1 p2
  rw [← inner_sub_right, eφ, inner_self_eq_norm_sq_to_K, norm_pow] at ch
  have ch' : ‖pack (still w ε f v t) - pack (still w ε f v b)‖ ^ 2 ≤ (lack w C G * M + B + 1 / w.k ^ 2 * (1 + |C| + ‖w.H‖) * M) * L * b ^ (1 - m) := by simpa using ch
  refine (Real.le_sqrt_of_sq_le ch').trans (le_of_eq ?_)
  have : b ^ (1 - m) = b ^ (-((m - 1) / 2)) * b ^ (-((m - 1) / 2)) := by rw [← Real.rpow_add b0]; ring_nf
  rw [Real.sqrt_mul (by positivity), this, Real.sqrt_mul_self (Real.rpow_nonneg b0.le _)]

/-- What is known is enough for a solution to settle. -/
theorem rests (T : Tame w C G) (a : w.Runs f v ρ) {S M B β m : ℝ} (K : Known w C f v ρ S M B β m) {ε : ℝ} (hε : ε * ε = 1) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ b, S ≤ b → ∀ t, b ≤ t → ‖pack (still w ε f v t) - pack (still w ε f v b)‖ ≤ N * b ^ (-((m - 1) / 2)) := by
  obtain ⟨N, N0, h⟩ := step T a K hε
  have δ0 : 0 < (m - 1) / 2 := by have := K.one; linarith
  have two : (2 : ℝ) ^ (-((m - 1) / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  exact ⟨N / (1 - 2 ^ (-((m - 1) / 2))), div_nonneg N0 (by linarith), doubling (g := fun s => pack (still w ε f v s)) (by have := K.S1; linarith) δ0 N0 h⟩

/-- **Every solution settles as a whole.** With its phases and the one time taken
    out, a solution changes after the size a by at most B a^(-(m-1)/2). -/
theorem settles (T : Tame w C G) (a : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Quiet w C f ρ A m) (hm : m ≤ 3 * w.q - 2 * w.r) {ε : ℝ} (hε : ε * ε = 1) :
    ∃ S B : ℝ, 1 ≤ S ∧ 0 ≤ B ∧ (∀ s, S ≤ s → Ok (f s) ∧ Ok (v s)) ∧
      ∀ b, S ≤ b → ∀ t, b ≤ t → ‖pack (still w ε f v t) - pack (still w ε f v b)‖ ≤ B * b ^ (-((m - 1) / 2)) := by
  obtain ⟨S, M, B, K⟩ := known T a hf Q hm
  obtain ⟨N, N0, h⟩ := rests T a K hε
  exact ⟨S, N, K.S1, N0, K.ok, h⟩

#print axioms doubling
#print axioms changes
#print axioms step
#print axioms rests
#print axioms settles
end Every
