import Slowly
import Cutoff

/- No solution escapes to strong waves: the part at large amplitudes is small,
   and it stays small for ever. -/
namespace Tight
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Fixed Smooth Level Stands Slopes Undress Weigh Spread Cutoff
open scoped ContDiff

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {f v ρ : ℝ → Shape n → V}

/-- One amplitude, as a weight. -/
noncomputable def coord (j : Fin n) (x : Shape n) : ℝ := x j

theorem coord_smooth (j : Fin n) : ContDiff ℝ ∞ (coord j) := (EuclideanSpace.proj j : Shape n →L[ℝ] ℝ).contDiff

theorem coord_tilt (j : Fin n) (e x : Shape n) : tilt (coord j) e x = e j := by
  show fderiv ℝ (EuclideanSpace.proj j : Shape n →L[ℝ] ℝ) x e = _
  rw [ContinuousLinearMap.fderiv]; rfl

theorem coord_leak (j : Fin n) (f : Shape n → V) (x : Shape n) : leak (coord j) f x = (2 : ℂ) • dir (axis j) f x := by
  have t2 : ∀ i, tilt (tilt (coord j) (axis i)) (axis i) x = 0 := fun i => by
    have : tilt (coord j) (axis i) = fun _ => (axis i : Shape n) j := funext fun x => coord_tilt j _ x
    rw [this]; show fderiv ℝ (fun _ => _) x _ = 0; rw [fderiv_const_apply]; rfl
  have one : ∀ i, (2 : ℂ) • put (tilt (coord j) (axis i)) (dir (axis i) f) x + put (tilt (tilt (coord j) (axis i)) (axis i)) f x = if j = i then (2 : ℂ) • dir (axis j) f x else 0 := fun i => by
    rw [put, put, t2, coord_tilt, axis, EuclideanSpace.single_apply]
    split_ifs with h
    · subst h; simp [axis]
    · simp
  rw [leak, Finset.sum_congr rfl fun i _ => one i, Finset.sum_ite_eq]; simp

/-- What else acts is small against the whole solution. -/
theorem plain (hU : ContDiff ℝ ∞ w.U) (a : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Mild w f ρ A m) {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) {s : ℝ} (s1 : 1 ≤ s) :
    w.pace s * ‖pack (put g (ρ s))‖ ≤ A * s ^ (-m) * ‖pack (put g (f s))‖ := by
  have s0 : 0 < s := by linarith
  have pc := pace_pos (w := w) s0
  have A0 := Q.A0
  have P : 0 < s ^ (-m) := Real.rpow_pos_of_pos s0 _
  obtain ⟨of, -, or⟩ := ok_all hU a hf s0
  have := cover_one (F := pack (put g (ρ s))) (G := pack (put g (f s))) (c := A * s ^ (-m) / w.pace s) (by positivity) fun x => by
    rw [(put_ok hg or).at_, (put_ok hg of).at_, norm_put, norm_put, div_mul_eq_mul_div, le_div_iff₀ pc]
    have := mul_le_mul_of_nonneg_left (Q.here s s1 x) (abs_nonneg (g x))
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ pc] at this
  linarith

theorem put_one (f : Shape n → V) : put (fun _ => 1) f = f := by funext x; simp [put]

/-- A solution and its rate stay bounded. -/
theorem calm (hU : ContDiff ℝ ∞ w.U) (a : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Mild w f ρ A m) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ s in atTop, ‖pack (f s)‖ ≤ M ∧ ‖pack (v s)‖ ≤ M := by
  obtain ⟨S₀, hS⟩ := eventually_atTop.mp (Holds.dip_small w)
  have d : ∀ s, max S₀ 1 ≤ s → Holds.dip w s ≤ 1 / 2 := fun s h => hS s ((le_max_left _ _).trans h)
  have S1 := le_max_right S₀ 1
  generalize max S₀ 1 = S at d S1
  have b := fun t (ht : S ≤ t) => Holds.bound a (A := A) (B := 0) Q.one Q.A0 le_rfl (fun s s1 => by
    have := plain hU a hf Q (g := fun _ => 1) contDiff_const s1
    rw [put_one, put_one] at this; linarith) S1 d ht
  refine ⟨2 * (Real.exp (2 * A / (m - 1) + 1 / 2) * (Real.sqrt (Holds.size w f v S) + 0 / (m - 1) * S ^ (1 - m))), by rw [zero_div, zero_mul]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop S] with s hs
  have s0 : 0 < s := by linarith
  have l := Holds.size_low a s0 (d s hs)
  have := b s hs
  have r0 := Real.sqrt_nonneg (Holds.size w f v s)
  have e : ‖pack (v s)‖ ≤ Real.sqrt (Holds.size w f v s) := Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (by positivity)).trans l)
  exact ⟨(Holds.norm_le_size a s0 (d s hs)).trans (by linarith), by linarith⟩

/-- **No solution escapes to strong waves.** If its slopes grow more slowly than
    s^(q+1), then the solution times any amplitude stays bounded for ever. -/
theorem tight (hU : ContDiff ℝ ∞ w.U) (a : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Mild w f ρ A m) {M σ : ℝ} (M0 : 0 ≤ M) (hσ : σ < w.q + 1) (j : Fin n)
    (h : ∀ᶠ s in atTop, w.c * ‖pack (dir (axis j) (f s))‖ ≤ M * s ^ σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s in atTop, ‖pack (put (coord j) (f s))‖ ≤ K ∧ ‖pack (put (coord j) (v s))‖ ≤ K := by
  have hg := coord_smooth (n := n) j
  have R := weighs hU a hf hg
  have k0 := w.k0
  have A0 := Q.A0
  obtain ⟨S₀, hS⟩ := eventually_atTop.mp ((Holds.dip_small w).and h)
  have d : ∀ s, max S₀ 1 ≤ s → Holds.dip w s ≤ 1 / 2 ∧ w.c * ‖pack (dir (axis j) (f s))‖ ≤ M * s ^ σ := fun s h => hS s ((le_max_left _ _).trans h)
  have S1 := le_max_right S₀ 1
  generalize max S₀ 1 = S at d S1
  obtain ⟨m', hm'⟩ : ∃ m', m' = w.q + 2 - σ := ⟨_, rfl⟩
  have m1 : 0 < m' - 1 := by linarith
  let c := 2 * M / w.k
  have c1 : 0 ≤ c := by simp only [c]; positivity
  have key := fun t (ht : S ≤ t) => Work.bound R (A := A) (m := m) (μ := fun s => c * s ^ (-m')) (R := fun s => c / (1 - m') * s ^ (1 - m')) Q.one A0 S1 (fun s h => (d s h).1) ht
    (fun s hs => by
      have s1 : 1 ≤ s := S1.trans hs.1
      have s0 : 0 < s := by linarith
      have pc := pace_pos (w := w) s0
      obtain ⟨of, ov, or⟩ := ok_all hU a hf s0
      have P : ∀ p : ℝ, 0 < s ^ p := fun p => Real.rpow_pos_of_pos s0 p
      have l := Holds.size_low R s0 (d s hs.1).1
      have b1 := (Holds.b_pos (w := w) s0).1
      have hρ := plain hU a hf Q hg s1
      have e : pack (leaked w (coord j) f ρ s) = pack (put (coord j) (ρ s)) + ((w.b₁ s : ℝ) : ℂ) • ((2 : ℂ) • pack (dir (axis j) (f s))) := by
        ext x
        rw [(R.good s0).2.2.2.1, add_at, smul_at, smul_at, (put_ok hg or).at_, (of.dir _).at_, leaked, coord_leak]
      have up : w.pace s * ‖pack (leaked w (coord j) f ρ s)‖ ≤ A * s ^ (-m) * ‖pack (put (coord j) (f s))‖ + c * s ^ (-m') := by
        rw [e]
        have h1 := mul_le_mul_of_nonneg_left (norm_add_le (pack (put (coord j) (ρ s))) (((w.b₁ s : ℝ) : ℂ) • ((2 : ℂ) • pack (dir (axis j) (f s))))) pc.le
        rw [norm_smul, norm_smul, norm_real, Real.norm_of_nonneg b1, show ‖(2 : ℂ)‖ = 2 by norm_num] at h1
        have h2 : w.pace s * (w.b₁ s * (2 * ‖pack (dir (axis j) (f s))‖)) ≤ c * s ^ (-m') := by
          have e1 : s ^ (-m') = s ^ (-(w.q + 2)) * s ^ σ := by rw [← Real.rpow_add s0, hm']; ring_nf
          have := mul_le_mul_of_nonneg_left (d s hs.1).2 (by have := P (-(w.q + 2)); positivity : 0 ≤ 2 / w.k * s ^ (-(w.q + 2)))
          calc _ = w.pace s * w.b₁ s * (2 * ‖pack (dir (axis j) (f s))‖) := by ring
            _ = 2 / w.k * s ^ (-(w.q + 2)) * (w.c * ‖pack (dir (axis j) (f s))‖) := by rw [pace_b₁ s0]; ring
            _ ≤ _ := this
            _ = _ := by rw [e1]; simp only [c]; ring
        linarith
      have cs := (neg_le_abs _).trans ((abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (pack (put (coord j) (v s))) (pack (leaked w (coord j) f ρ s))))
      simp only at l ⊢
      have r2 := Real.sq_sqrt (le_trans (by positivity) l)
      have rt := Real.sqrt_nonneg (Holds.size w (fun s => put (coord j) (f s)) (fun s => put (coord j) (v s)) s)
      generalize Real.sqrt (Holds.size w (fun s => put (coord j) (f s)) (fun s => put (coord j) (v s)) s) = N at r2 rt ⊢
      rw [← r2] at l ⊢
      have x0 := norm_nonneg (pack (put (coord j) (v s)))
      have y0 := norm_nonneg (pack (put (coord j) (f s)))
      generalize ‖pack (put (coord j) (v s))‖ = X at *
      generalize ‖pack (put (coord j) (f s))‖ = Y at *
      have XN : X ≤ N := (sq_le_sq₀ x0 rt).mp (by linarith [sq_nonneg Y])
      have XY : X * Y ≤ N ^ 2 := by nlinarith [sq_nonneg (X - Y / 2), sq_nonneg X, sq_nonneg Y]
      have h1 := mul_le_mul_of_nonneg_left cs (by linarith : 0 ≤ 2 * w.pace s)
      have h2 := mul_le_mul_of_nonneg_left up x0
      have h3 := mul_le_mul_of_nonneg_left XY (mul_nonneg A0 (P (-m)).le)
      have h4 := mul_le_mul_of_nonneg_right XN (mul_nonneg c1 (P (-m')).le)
      linarith)
    (fun s hs => mul_nonneg c1 (Real.rpow_nonneg (by linarith [hs.1]) _))
    (fun s hs => by
      refine ((power (1 - m') (by linarith [hs.1])).const_mul (c / (1 - m'))).congr_deriv ?_
      have : 1 - m' ≠ 0 := by linarith
      rw [show 1 - m' - 1 = -m' by ring]; field_simp)
  refine ⟨2 * (Real.exp (A / (m - 1) + 1 / 2) * (Real.sqrt (Holds.size w (fun s => put (coord j) (f s)) (fun s => put (coord j) (v s)) S) + c / (m' - 1))), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop S] with s hs
  have s0 : 0 < s := by linarith
  have l := Holds.size_low R s0 (d s hs).1
  have k := key s hs
  have up : c / (1 - m') * s ^ (1 - m') - c / (1 - m') * S ^ (1 - m') ≤ c / (m' - 1) := by
    have e : c / (1 - m') = -(c / (m' - 1)) := by rw [show 1 - m' = -(m' - 1) by ring, div_neg]
    have c2 : 0 ≤ c / (m' - 1) := by positivity
    have h1 := mul_nonneg c2 (Real.rpow_nonneg s0.le (1 - m'))
    have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos S1 (by linarith) : S ^ (1 - m') ≤ 1) c2
    rw [e]; linarith
  have k' := k.trans (mul_le_mul_of_nonneg_left (add_le_add_left up _) (Real.exp_pos _).le)
  have r0 := Real.sqrt_nonneg (Holds.size w (fun s => put (coord j) (f s)) (fun s => put (coord j) (v s)) s)
  have e : ‖pack (put (coord j) (v s))‖ ≤ Real.sqrt (Holds.size w (fun s => put (coord j) (f s)) (fun s => put (coord j) (v s)) s) := Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (by positivity)).trans l)
  exact ⟨(Holds.norm_le_size R s0 (d s hs).1).trans (by linarith), by linarith⟩

/-! ## The part at large amplitudes -/

theorem norm_le_coords (x : Shape n) : ‖x‖ ≤ ∑ j, |x j| := by
  conv_lhs => rw [parts_of x]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [norm_smul, axis, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs]

/-- The part beyond the amplitude R is at most of the order 1/R. -/
theorem outer {R : ℝ} (R0 : 0 < R) {f : Shape n → V} (o : Ok f) : ‖pack (put (fun x => 1 - cut R x) f)‖ ≤ 1 / R * ∑ j, ‖pack (put (coord j) f)‖ := by
  have hc : ContDiff ℝ ∞ fun x : Shape n => 1 - cut R x := contDiff_const.sub (cut_smooth R)
  have := cover Finset.univ (F := pack (put (fun x => 1 - cut R x) f)) (G := fun j => pack (put (coord j) f)) (c := fun _ => 1 / R) (fun _ _ => by positivity) fun x => by
    simp only [fun j => (put_ok (coord_smooth j) o).at_ x, norm_put]
    rw [(put_ok hc o).at_, norm_put, ← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    obtain ⟨c0, c1⟩ := cut_range R x
    rw [abs_of_nonneg (by linarith)]
    have l := norm_le_coords x
    by_cases h : ‖x‖ ≤ R
    · rw [cut_one R0 h, sub_self]; exact mul_nonneg (by positivity) ((norm_nonneg _).trans l)
    · push_neg at h
      have : 1 ≤ 1 / R * ∑ j, |x j| := by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ R0]; linarith
      simp only [coord]; linarith
  rwa [← Finset.mul_sum] at this

#print axioms calm
#print axioms tight
#print axioms outer
end Tight
