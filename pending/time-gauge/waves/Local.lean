import Tight
import Every

/- The part of a solution inside a fixed amplitude, as a solution of its own in a
   universe whose shape energy is bounded. -/
namespace Local
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Fixed Smooth Level Stands Slopes Undress Weigh Spread Cutoff Tight
open scoped ContDiff

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {f v ρ : ℝ → Shape n → V}

/-! ## Slopes driven from outside -/

/-- A solution driven at the rate K s^(β-1) grows at most like s^β. -/
theorem driven (a : w.Runs f v ρ) {A K m β S : ℝ} (m1 : 1 < m) (A0 : 0 ≤ A) (K0 : 0 ≤ K) (β0 : 0 < β) (S1 : 1 ≤ S) (d : ∀ s, S ≤ s → Holds.dip w s ≤ 1 / 2)
    (h : ∀ s, S ≤ s → w.pace s * ‖pack (ρ s)‖ ≤ A * s ^ (-m) * ‖pack (f s)‖ + K * s ^ (β - 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, S ≤ s → ‖pack (f s)‖ ≤ M * s ^ β ∧ ‖pack (v s)‖ ≤ M * s ^ β := by
  have key := fun t (ht : S ≤ t) => Work.bound a (A := A) (m := m) (μ := fun s => K * s ^ (β - 1)) (R := fun s => K / β * s ^ β) m1 A0 S1 d ht
    (fun s hs => by
      have s0 : 0 < s := by linarith [hs.1]
      have pc := pace_pos (w := w) s0
      have P : ∀ p : ℝ, 0 < s ^ p := fun p => Real.rpow_pos_of_pos s0 p
      have l := Holds.size_low a s0 (d s hs.1)
      have up := h s hs.1
      have cs := (neg_le_abs _).trans ((abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (pack (v s)) (pack (ρ s))))
      simp only at l ⊢
      have r2 := Real.sq_sqrt (le_trans (by positivity) l)
      have rt := Real.sqrt_nonneg (Holds.size w f v s)
      generalize Real.sqrt (Holds.size w f v s) = N at r2 rt ⊢
      rw [← r2] at l ⊢
      have x0 := norm_nonneg (pack (v s))
      have y0 := norm_nonneg (pack (f s))
      generalize ‖pack (v s)‖ = X at *
      generalize ‖pack (f s)‖ = Y at *
      have XN : X ≤ N := (sq_le_sq₀ x0 rt).mp (by linarith [sq_nonneg Y])
      have XY : X * Y ≤ N ^ 2 := by nlinarith [sq_nonneg (X - Y / 2), sq_nonneg X, sq_nonneg Y]
      have h1 := mul_le_mul_of_nonneg_left cs (by linarith : 0 ≤ 2 * w.pace s)
      have h2 := mul_le_mul_of_nonneg_left up x0
      have h3 := mul_le_mul_of_nonneg_left XY (mul_nonneg A0 (P (-m)).le)
      have h4 := mul_le_mul_of_nonneg_right XN (mul_nonneg K0 (P (β - 1)).le)
      linarith)
    (fun s hs => mul_nonneg K0 (Real.rpow_nonneg (by linarith [hs.1]) _))
    (fun s hs => by
      refine ((power β (by linarith [hs.1])).const_mul (K / β)).congr_deriv ?_
      field_simp)
  have r0 := Real.sqrt_nonneg (Holds.size w f v S)
  refine ⟨2 * (Real.exp (A / (m - 1) + 1 / 2) * (Real.sqrt (Holds.size w f v S) + K / β)), by positivity, fun s hs => ?_⟩
  have s1 : 1 ≤ s := S1.trans hs
  have s0 : 0 < s := by linarith
  have l := Holds.size_low a s0 (d s hs)
  have t1 : 1 ≤ s ^ β := Real.one_le_rpow s1 β0.le
  have k0 : 0 ≤ K / β := by positivity
  have k1 : Real.sqrt (Holds.size w f v S) + (K / β * s ^ β - K / β * S ^ β) ≤ (Real.sqrt (Holds.size w f v S) + K / β) * s ^ β := by
    have := mul_nonneg k0 (Real.rpow_nonneg (by linarith : 0 ≤ S) β)
    have := le_mul_of_one_le_right r0 t1
    linarith
  have k' := (key s hs).trans (mul_le_mul_of_nonneg_left k1 (Real.exp_pos _).le)
  have r1 := Real.sqrt_nonneg (Holds.size w f v s)
  have e : ‖pack (v s)‖ ≤ Real.sqrt (Holds.size w f v s) := Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (by positivity)).trans l)
  exact ⟨(Holds.norm_le_size a s0 (d s hs)).trans (by linarith), by linarith⟩

/-! ## Weights that vanish at large amplitudes -/

theorem fits_in {g : Shape n → ℝ} (hg : Continuous g) (c : HasCompactSupport g) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |g x| ≤ B := by
  obtain ⟨B, h⟩ := hg.bounded_above_of_compact_support c
  exact ⟨B, (norm_nonneg _).trans (h 0), fun x => h x⟩

theorem tilt_bounded {g : Shape n → ℝ} (c : HasCompactSupport g) (e : Shape n) : HasCompactSupport (tilt g e) := c.fderiv_apply ℝ e

theorem put_le {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) {B : ℝ} (B0 : 0 ≤ B) (h : ∀ x, |g x| ≤ B) {f : Shape n → V} (o : Ok f) : ‖pack (put g f)‖ ≤ B * ‖pack f‖ :=
  cover_one B0 fun x => by rw [(put_ok hg o).at_, o.at_, norm_put]; exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

theorem dir_sum {ι : Type*} (t : Finset ι) {F : ι → Shape n → V} (h : ∀ i, Ok (F i)) (e x : Shape n) : dir e (fun x => ∑ i ∈ t, F i x) x = ∑ i ∈ t, dir e (F i) x := by
  show fderiv ℝ (fun x => ∑ i ∈ t, F i x) x e = _
  rw [fderiv_fun_sum fun i _ => (one_of (h i).1).differentiable le_rfl x, ContinuousLinearMap.sum_apply]; rfl

/-- All second slopes are bounded by the kinetic energy. -/
theorem double {f : Shape n → V} (o : Ok f) (i j : Fin n) : ‖pack (dir (axis i) (dir (axis j) f))‖ ≤ ‖pack (kin f)‖ := by
  have k := kin_with (top_two o.kin.1) o.kin.2 (top_two o.1) o.2
  have each : ∀ j, (inner ℂ (pack (dir (axis j) (kin f))) (pack (dir (axis j) f))).re = ∑ i, ‖pack (dir (axis i) (dir (axis j) f))‖ ^ 2 := fun j => by
    have oj := o.dir (axis j)
    have e : dir (axis j) (kin f) = kin (dir (axis j) f) := funext fun x => dir_kin o.1 _ x
    rw [e, ← kin_sym (top_two oj.1) oj.2 (top_two oj.1) oj.2, kin_with (top_two oj.1) oj.2 (top_two oj.1) oj.2, re_sum]
    exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq (𝕜 := ℂ) _
  have s : ‖pack (kin f)‖ ^ 2 = ∑ j, ∑ i, ‖pack (dir (axis i) (dir (axis j) f))‖ ^ 2 := by
    have : (inner ℂ (pack (kin f)) (pack (kin f))).re = ‖pack (kin f)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← this, k, re_sum]; exact Finset.sum_congr rfl fun j _ => each j
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [s]
  exact (Finset.single_le_sum (f := fun i => ‖pack (dir (axis i) (dir (axis j) f))‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun j => ∑ i, ‖pack (dir (axis i) (dir (axis j) f))‖ ^ 2) (fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ j))

theorem slope_one {f : Shape n → V} (o : Ok f) (j : Fin n) : ‖pack (dir (axis j) f)‖ ≤ ‖pack f‖ + ‖pack (kin f)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ((Actual.slope_le o j).trans ?_)
  nlinarith [norm_nonneg (pack f), norm_nonneg (pack (kin f))]

/-- The slope of a state with a weight. -/
theorem dir_put_le {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) {B : ℝ} (B0 : 0 ≤ B) {e : Shape n} (h : ∀ x, |g x| ≤ B) (h' : ∀ x, |tilt g e x| ≤ B) {f : Shape n → V} (o : Ok f) :
    ‖pack (dir e (put g f))‖ ≤ B * (‖pack (dir e f)‖ + ‖pack f‖) := by
  have k : pack (dir e (put g f)) = pack (put g (dir e f)) + pack (put (tilt g e) f) := by
    ext x; rw [((put_ok hg o).dir e).at_, add_at, (put_ok hg (o.dir e)).at_, (put_ok (tilt_top hg e) o).at_, dir_put (real_one hg) (one_of o.1)]
  rw [k]
  have := (norm_add_le _ _).trans (add_le_add (put_le hg B0 h (o.dir e)) (put_le (tilt_top hg e) B0 h' o))
  linarith

/-- **What leaks through a cutoff, and its slopes.** -/
theorem leak_le {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) (c : HasCompactSupport g) : ∃ B : ℝ, 0 ≤ B ∧ ∀ f : Shape n → V, Ok f →
    ‖pack (leak g f)‖ ≤ B * (∑ j, ‖pack (dir (axis j) f)‖ + ‖pack f‖) ∧ ∀ i, ‖pack (dir (axis i) (leak g f))‖ ≤ B * (‖pack (kin f)‖ + ‖pack f‖) := by
  have h1 := fun j => tilt_top hg (axis j)
  have h2 := fun j => tilt_top (h1 j) (axis j)
  have c1 := fun j : Fin n => tilt_bounded c (axis j)
  have c2 := fun j => tilt_bounded (c1 j) (axis j)
  choose B₁ p₁ b₁ using fun j => fits_in (h1 j).continuous (c1 j)
  choose B₂ p₂ b₂ using fun j => fits_in (h2 j).continuous (c2 j)
  choose B₃ p₃ b₃ using fun p : Fin n × Fin n => fits_in (tilt_top (h1 p.1) (axis p.2)).continuous (tilt_bounded (c1 p.1) (axis p.2))
  choose B₄ p₄ b₄ using fun p : Fin n × Fin n => fits_in (tilt_top (h2 p.1) (axis p.2)).continuous (tilt_bounded (c2 p.1) (axis p.2))
  let B := ∑ j, B₁ j + ∑ j, B₂ j + ∑ p, B₃ p + ∑ p, B₄ p
  have q1 : 0 ≤ ∑ j, B₁ j := Finset.sum_nonneg fun j _ => p₁ j
  have q2 : 0 ≤ ∑ j, B₂ j := Finset.sum_nonneg fun j _ => p₂ j
  have q3 : 0 ≤ ∑ p, B₃ p := Finset.sum_nonneg fun j _ => p₃ j
  have q4 : 0 ≤ ∑ p, B₄ p := Finset.sum_nonneg fun j _ => p₄ j
  have B0 : 0 ≤ B := by simp only [B]; linarith
  have k1 : ∀ j x, |tilt g (axis j) x| ≤ B := fun j x => (b₁ j x).trans (by have := Finset.single_le_sum (f := B₁) (fun j _ => p₁ j) (Finset.mem_univ j); simp only [B]; linarith)
  have k2 : ∀ j x, |tilt (tilt g (axis j)) (axis j) x| ≤ B := fun j x => (b₂ j x).trans (by have := Finset.single_le_sum (f := B₂) (fun j _ => p₂ j) (Finset.mem_univ j); simp only [B]; linarith)
  have k3 : ∀ j i x, |tilt (tilt g (axis j)) (axis i) x| ≤ B := fun j i x => (b₃ (j, i) x).trans (by have := Finset.single_le_sum (f := B₃) (fun j _ => p₃ j) (Finset.mem_univ (j, i)); simp only [B]; linarith)
  have k4 : ∀ j i x, |tilt (tilt (tilt g (axis j)) (axis j)) (axis i) x| ≤ B := fun j i x => (b₄ (j, i) x).trans (by have := Finset.single_le_sum (f := B₄) (fun j _ => p₄ j) (Finset.mem_univ (j, i)); simp only [B]; linarith)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨B * (2 + 8 * n), by positivity, fun f o => ?_⟩
  have o1 : ∀ j, Ok fun x => (2 : ℂ) • put (tilt g (axis j)) (dir (axis j) f) x := fun j => (put_ok (h1 j) (o.dir _)).smul 2
  have o2 : ∀ j, Ok (put (tilt (tilt g (axis j)) (axis j)) f) := fun j => put_ok (h2 j) o
  have oj : ∀ j, Ok fun x => (2 : ℂ) • put (tilt g (axis j)) (dir (axis j) f) x + put (tilt (tilt g (axis j)) (axis j)) f x := fun j => (o1 j).add (o2 j)
  have ol := leak_ok hg o
  have f0 := norm_nonneg (pack f)
  have K0 := norm_nonneg (pack (kin f))
  constructor
  · have e : pack (leak g f) = ∑ j, ((2 : ℂ) • pack (put (tilt g (axis j)) (dir (axis j) f)) + pack (put (tilt (tilt g (axis j)) (axis j)) f)) := by
      ext x; rw [ol.at_, sum_at, leak]
      exact Finset.sum_congr rfl fun j _ => by rw [add_at, smul_at, (put_ok (h1 j) (o.dir _)).at_, (o2 j).at_]
    have each : ∀ j, ‖(2 : ℂ) • pack (put (tilt g (axis j)) (dir (axis j) f)) + pack (put (tilt (tilt g (axis j)) (axis j)) f)‖ ≤ 2 * B * ‖pack (dir (axis j) f)‖ + B * ‖pack f‖ := fun j => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have := put_le (h1 j) B0 (k1 j) (o.dir (axis j)); have := put_le (h2 j) B0 (k2 j) o
      linarith
    rw [e]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => each j)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have D0 : 0 ≤ ∑ j, ‖pack (dir (axis j) f)‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    have a1 := mul_nonneg (mul_nonneg B0 n0) D0
    have a2 := mul_nonneg (mul_nonneg B0 n0) f0
    have a3 := mul_nonneg B0 f0
    linarith
  · intro i
    have e : pack (dir (axis i) (leak g f)) = ∑ j, ((2 : ℂ) • pack (dir (axis i) (put (tilt g (axis j)) (dir (axis j) f))) + pack (dir (axis i) (put (tilt (tilt g (axis j)) (axis j)) f))) := by
      ext x; rw [(ol.dir _).at_, sum_at]
      rw [show leak g f = fun x => ∑ j, ((2 : ℂ) • put (tilt g (axis j)) (dir (axis j) f) x + put (tilt (tilt g (axis j)) (axis j)) f x) from rfl, dir_sum _ oj]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_at, smul_at, ((put_ok (h1 j) (o.dir _)).dir _).at_, ((o2 j).dir _).at_, dir_add (one_of (o1 j).1) (one_of (o2 j).1), dir_scale (one_of (put_ok (h1 j) (o.dir _)).1)]
    have each : ∀ j, ‖(2 : ℂ) • pack (dir (axis i) (put (tilt g (axis j)) (dir (axis j) f))) + pack (dir (axis i) (put (tilt (tilt g (axis j)) (axis j)) f))‖ ≤ 8 * B * (‖pack (kin f)‖ + ‖pack f‖) := fun j => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have a1 := dir_put_le (h1 j) B0 (k1 j) (k3 j i) (o.dir (axis j))
      have a2 := dir_put_le (h2 j) B0 (k2 j) (k4 j i) o
      have b1 := mul_le_mul_of_nonneg_left (add_le_add (double o i j) (slope_one o j)) B0
      have b2 := mul_le_mul_of_nonneg_left (add_le_add_right (slope_one o i) ‖pack f‖) B0
      have b3 := mul_nonneg B0 f0
      have b4 := mul_nonneg B0 K0
      linarith
    rw [e]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => each j)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := mul_nonneg B0 (add_nonneg K0 f0)
    linarith

#print axioms driven
#print axioms double
#print axioms leak_le
end Local
