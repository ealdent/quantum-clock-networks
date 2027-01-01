import Twohands

/- **The marks of the slow wave tell the rounds of the fast wave apart.** `Newround.new_round` is about all times of one round of the slow wave. Here it is written for the marks: the marks are so close that the sum over the marks is nearly the integral (`marks_differ`). The speed of the matter has a bound (`own_lip`), so nothing is missed between two marks. -/
namespace Markrounds
open MeasureTheory ContinuousLinearMap Cells Cellrest Goodcuts Cellcourse
open OneTime (turn turn_norm)
open Waveclocks (energy)
open Bodycourse Drifting Onedipole Norepeat Newround Twohands

/-- A sum over close marks is nearly the integral. -/
theorem marks_integral {g : ℝ → ℝ} (gc : Continuous g) {L τ : ℝ} (τ0 : 0 < τ) (lip : ∀ t t', |g t - g t'| ≤ L * |t - t'|) (N : ℕ) : ∫ t in (0 : ℝ)..N * τ, g t ≤ τ * ∑ j ∈ Finset.range N, g (j * τ) + N * (L * τ ^ 2) := by
  have ad := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g) (a := fun i : ℕ => i * τ) (n := N) fun i _ => gc.intervalIntegrable _ _
  simp only [Nat.cast_zero, zero_mul] at ad
  rw [← ad, Finset.mul_sum]
  have L0 : 0 ≤ L := by simpa using (abs_nonneg _).trans (lip 0 1)
  have each : ∀ j ∈ Finset.range N, ∫ t in (j * τ)..((j + 1 : ℕ) * τ), g t ≤ τ * g (j * τ) + L * τ ^ 2 := fun j _ => by
    have le : (j : ℝ) * τ ≤ (j + 1 : ℕ) * τ := by push_cast; nlinarith
    have k := intervalIntegral.integral_mono_on le (gc.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (c := g (j * τ) + L * τ)) fun t ht => by
      have a := (abs_le.mp (lip t (j * τ))).2
      have b : |t - j * τ| ≤ τ := by
        rw [abs_of_nonneg (by linarith [ht.1])]
        have := ht.2
        push_cast at this
        linarith
      have := mul_le_mul_of_nonneg_left b L0
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at k
    refine k.trans (le_of_eq ?_)
    push_cast
    ring
  refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem two_size {f₀ : ℝ} {q : ℕ} {a₀ G : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ Allowed a₀ G) (t : ℝ) : |two f₀ q p t| ≤ 2 * G := by
  have a := mul_le_of_le_one_right (abs_nonneg p.1) (Real.abs_cos_le_one (f₀ * t))
  have b := mul_le_of_le_one_right (abs_nonneg p.2.1) (Real.abs_cos_le_one (q * f₀ * t + p.2.2))
  have c := abs_add_le (p.1 * Real.cos (f₀ * t)) (p.2.1 * Real.cos (q * f₀ * t + p.2.2))
  rw [abs_mul, abs_mul] at c
  have := hp.2.1
  have := hp.2.2.1
  unfold two
  linarith

/-- The state of the matter changes with a bounded speed. -/
theorem own_lip {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) {F : ℝ → ℝ} {G : ℝ} (hF : ∀ t, |F t| ≤ 2 * G) {ψ : ℝ → W} (run : Runs h d F ψ) (len : ∀ t, ‖ψ t‖ = ‖ψ 0‖) (t t' : ℝ) : ‖own (ψ t) - own (ψ t')‖ ≤ 2 * (‖h‖ + 2 * G * ‖d‖) * ‖ψ 0‖ ^ 2 * |t - t'| := by
  have k := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * (‖h‖ + 2 * G * ‖d‖) * ‖ψ 0‖ ^ 2) (fun u _ => (own_runs self sym run u).hasDerivWithinAt) (fun u _ => ?_) (Set.mem_univ t') (Set.mem_univ t)
  · rwa [Real.norm_eq_abs] at k
  · rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine (acts_small _ _).trans ?_
    have a : ‖h + (F u : ℂ) • d‖ ≤ ‖h‖ + 2 * G * ‖d‖ := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hF u) (norm_nonneg d)
    have b := own_small (ψ u)
    rw [len] at b
    have := mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)
    linarith

/-- **The marks see the difference between the rounds**, in one history. -/
theorem marks_differ {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) {f₀ a₀ G y : ℝ} (f0 : 0 < f₀) {q r i : ℕ} (rq : r < q) (i0 : 0 < i) {p : ℝ × ℝ × ℝ} (hp : p ∈ Allowed a₀ G) {ψ : ℝ → W} (run : Runs h d (two f₀ q p) ψ) (len : ∀ t, ‖ψ t‖ = ‖ψ 0‖) (much : y * ‖ψ 0‖ ^ 2 ≤ differs f₀ q r ψ) :
    2 * (q * i : ℕ) * ‖ψ 0‖ ^ 2 * (y / (2 * Real.pi / f₀) - 4 * (‖h‖ + 2 * G * ‖d‖) * (Real.pi / ((q * i : ℕ) * f₀))) ≤ ∑ j ∈ Finset.range (2 * i * (q - r)), ‖own (ψ ((j + 2 * i * r : ℕ) * (Real.pi / ((q * i : ℕ) * f₀)))) - own (ψ (j * (Real.pi / ((q * i : ℕ) * f₀))))‖ := by
  have q0 : 0 < q := by omega
  have qr : (0 : ℝ) < q := by exact_mod_cast q0
  have ir : (0 : ℝ) < i := by exact_mod_cast i0
  have pi := Real.pi_pos
  set τ := Real.pi / ((q * i : ℕ) * f₀) with hτ
  have τe : τ = Real.pi / (q * i * f₀) := by rw [hτ]; push_cast; rfl
  have τ0 : 0 < τ := by rw [τe]; positivity
  set s := r * (2 * Real.pi / (q * f₀)) with hs
  set K := ‖h‖ + 2 * G * ‖d‖ with hK
  have G0 : 0 ≤ G := (abs_nonneg _).trans hp.2.1
  have K0 : 0 ≤ K := by positivity
  have lip := own_lip self sym (two_size (f₀ := f₀) (q := q) hp) run len
  rw [← hK] at lip
  have pc := run.cont
  have gc : Continuous fun t => ‖own (ψ (t + s)) - own (ψ t)‖ := ((own_flows.comp (pc.comp (by fun_prop))).sub (own_flows.comp pc)).norm
  have gl : ∀ t t', |‖own (ψ (t + s)) - own (ψ t)‖ - ‖own (ψ (t' + s)) - own (ψ t')‖| ≤ 4 * K * ‖ψ 0‖ ^ 2 * |t - t'| := fun t t' => by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have e : own (ψ (t + s)) - own (ψ t) - (own (ψ (t' + s)) - own (ψ t')) = (own (ψ (t + s)) - own (ψ (t' + s))) - (own (ψ t) - own (ψ t')) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have a := lip (t + s) (t' + s)
    rw [add_sub_add_right_eq_sub] at a
    have b := lip t t'
    linarith
  have N1 : ((2 * i * (q - r) : ℕ) : ℝ) = 2 * i * (q - r) := by rw [Nat.cast_mul, Nat.cast_sub rq.le]; push_cast; ring
  have top : ((2 * i * (q - r) : ℕ) : ℝ) * τ = (1 - (r : ℝ) / q) * (2 * Real.pi / f₀) := by rw [N1, τe]; field_simp
  have k := marks_integral gc τ0 gl (2 * i * (q - r))
  rw [top] at k
  have big := much.trans k
  have at_j : ∀ j : ℕ, (j : ℝ) * τ + s = (j + 2 * i * r : ℕ) * τ := fun j => by rw [hs, τe]; push_cast; field_simp
  simp only [at_j] at big
  set D := ∑ j ∈ Finset.range (2 * i * (q - r)), ‖own (ψ ((j + 2 * i * r : ℕ) * τ)) - own (ψ (j * τ))‖ with hD
  have one : 2 * (q * i : ℕ) * τ = 2 * Real.pi / f₀ := by rw [τe]; push_cast; field_simp
  have P0 : 0 < 2 * Real.pi / f₀ := by positivity
  have J0 : (0 : ℝ) < 2 * (q * i : ℕ) := by push_cast; positivity
  have less : ((2 * i * (q - r) : ℕ) : ℝ) * (4 * K * ‖ψ 0‖ ^ 2 * τ ^ 2) ≤ 2 * (q * i : ℕ) * (4 * K * ‖ψ 0‖ ^ 2 * τ ^ 2) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [N1]
    push_cast
    nlinarith [mul_nonneg ir.le (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  refine le_of_mul_le_mul_left ?_ τ0
  rw [← one]
  have e : τ * (2 * (q * i : ℕ) * ‖ψ 0‖ ^ 2 * (y / (2 * (q * i : ℕ) * τ) - 4 * K * τ)) = y * ‖ψ 0‖ ^ 2 - 2 * (q * i : ℕ) * (4 * K * ‖ψ 0‖ ^ 2 * τ ^ 2) := by
    field_simp
  rw [e]
  linarith

#print axioms marks_integral
#print axioms two_size
#print axioms own_lip
#print axioms marks_differ
end Markrounds
