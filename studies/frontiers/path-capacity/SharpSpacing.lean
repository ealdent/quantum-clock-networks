import Frontiers.path_capacity.extensions.FastestClock

/-! In the range where keeping enough trials limits the performance, every occupied pair of distinct energies must saturate the sharp sine estimate. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

variable {C : Clock d} {x t : ℝ}

theorem saturated {a : ℝ} (h : 0 < x) (v : x ≤ π/2) (k : x ≤ |a|) (u : |t| ≤ 1)
    (w : sin (a*t)^2 = a^2 * gain x ^ 2) : |a| = x ∧ |t| = 1 := by
  have e : |sin (a*t)| = |a| * gain x := by
    apply (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (abs_nonneg _) (gain_pos h v).le)).mp
    rw [mul_pow,sq_abs,sq_abs,w]
  have r : x = |a| := k.eq_or_lt.resolve_right fun l => (strict_cap h v u l).ne e
  rw [← r,gain,mul_div_cancel₀ _ h.ne'] at e
  refine ⟨r.symm,u.eq_or_lt.resolve_right ?_⟩
  intro p
  have y : |a*t| < x := by rw [abs_mul,← r];exact mul_lt_of_lt_one_right h p
  have z := strictMonoOn_sin (a:=|a*t|) (b:=x)
    ⟨by linarith [pi_pos,abs_nonneg (a*t)],y.le.trans v⟩ ⟨by linarith [pi_pos],v⟩ y
  have b := sin_nonneg_of_nonneg_of_le_pi (abs_nonneg (a*t)) (by linarith [pi_pos])
  rw [← abs_of_nonneg b] at z
  rcases le_total 0 (a*t) with l|l
  · rw [abs_of_nonneg l,e] at z
    exact (lt_irrefl _ z)
  rw [abs_of_nonpos l,sin_neg,abs_neg,e] at z
  exact (lt_irrefl _ z)

theorem exact_terms (h : 0 < x) (v : x ≤ π/2) (k : spaced C x) (u : |t| ≤ 1)
    (e : sin (C.distance t) = C.spread * gain x)
    (i j : Fin d) (a : 0 < C.p i) (b : 0 < C.p j) (n : C.energy i ≠ C.energy j) :
    |(C.energy j-C.energy i)/2| = x ∧ |t| = 1 := by
  have w : (∑ i, ∑ j, term C t i j) = ∑ i, ∑ j, ceiling C x i j := by
    unfold term
    rw [← C.sine_squared,summed,e]
  have r := (sum_eq_sum_iff_of_le (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => across h v k u i j))).mp w i (mem_univ _)
  have f := (sum_eq_sum_iff_of_le (s:=univ) (fun j _ => across h v k u i j)).mp r j (mem_univ _)
  rw [term,ceiling,mul_assoc (2*(_*_))] at f
  apply saturated h v (k i j a b n) u
  rw [div_mul_eq_mul_div]
  exact mul_left_cancel₀ (by positivity : 2 * (C.p i*C.p j) ≠ 0) f

theorem two (p : 0 < C.spread) :
    ∃ i j, 0 < C.p i ∧ 0 < C.p j ∧ C.energy i ≠ C.energy j := by
  by_contra! n
  have a : C.variance = 0 := by
    rw [← C.two_draws]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    rcases (C.pos i).eq_or_lt with l|l
    · simp [← l]
    rcases (C.pos j).eq_or_lt with r|r
    · simp [← r]
    simp [n i j l r]
  simp [Clock.spread,a] at p

theorem limited {L : ℝ} (h : 0 < x) (v : x ≤ π/2) (k : spaced C x) (u : |t| ≤ 1)
    (l : 0 < L) (b : C.spread ≤ L) (e : L * gain x ≤ sin (C.distance t)) :
    C.spread = L ∧ |t| = 1 ∧ fixedGap C x := by
  have w := whole h v k u
  have a := le_antisymm b (le_of_mul_le_mul_right (e.trans w) (gain_pos h v))
  have f := exact_terms h v k u (w.antisymm (by rwa [a]))
  obtain ⟨i,j,p,r,n⟩ := two (l.trans_eq a.symm)
  exact ⟨a,(f i j p r n).2,fun i j p r n => (f i j p r n).1⟩

end
end ChosenDate
