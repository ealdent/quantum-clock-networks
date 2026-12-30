import ModularTime.ChainBand

noncomputable section
namespace ModularTime.Harmonics
open Real Set MeasureTheory Filter Topology

variable {m n k p : ℕ} {f g : ℝ → ℝ}

theorem sc_top (h : 0 < n) (e : 0 < k) :
    int (fun t => S n t*C k t*S (n+k) t) = π/4 := by
  have l := sc_diff n k
  have a := l.zero (n+k) (by omega)
  have b := sine_diag (show 0 < n+k by omega)
  have r : (fun t => S n t*C k t*S (n+k) t) =
      fun t => ((1/2:ℝ)*S (n+k) t + 1/2 * sin ((n:ℝ)*t-k*t))*S (n+k) t := by
    exact congrArg (fun w : ℝ → ℝ => fun t => w t*S (n+k) t) (sc_eq n k)
  rw [r]
  simp only [add_mul,mul_assoc]
  rw [int_add (continuous_const.mul ((scont _).mul (scont _)))
    (continuous_const.mul (l.cont.mul (scont _)))]
  unfold int at *
  rw [integral_const_mul,integral_const_mul,a,b]
  ring

theorem nonzero_top (e : m < n+k) (b : Low m f) (h : 0 < n) (p : 0 < k)
    {a : ℝ} (q : a ≠ 0) : ∃ t, f t - a*(S n t*C k t) ≠ 0 := by
  by_contra! z
  have r : f = fun t => a*(S n t*C k t) := funext fun t => sub_eq_zero.mp (z t)
  have j := b.zero (n+k) e
  rw [r] at j
  simp only [mul_assoc a] at j
  unfold int at j
  rw [integral_const_mul] at j
  have w := sc_top h p
  unfold int at w
  rw [w] at j
  exact (mul_ne_zero q (by positivity)) j

/-- A phase reference propagated along a strictly rising frequency list.
The coefficient may change sign or vanish after the initial layer. -/
inductive Signal : ℕ → ℕ → (ℝ → ℝ) → Prop
  | begin {n k : ℕ} {a : ℝ} (h : 0 < n) (b : n < k) (m : a ≠ 0) :
      Signal n k (fun t => a*(S n t*C 0 t) - a*(S n t*C k t))
  | push {p n k : ℕ} {f : ℝ → ℝ} (y : Signal p n f) (b : n < k) (a : ℝ) :
      Signal n k (fun t => f t + a*(S n t*C p t) - a*(S n t*C k t))

/-- Non-cancellation without any distinct-gap assumption. -/
theorem Signal.properties (a : Signal p n f) :
    0 < p ∧ p < n ∧ Low (p+n) f ∧ ∃ t, f t ≠ 0 := by
  induction a with
  | @begin n k a h b m =>
    have z := (sc_low n 0).mul a
    exact ⟨h,b,(z.mono (by omega)).sub ((sc_low _ _).mul _),
      nonzero_top (by omega) z h (by omega) m⟩
  | @push p n k f y b a ih =>
    obtain ⟨h,l,r,s⟩ := ih
    have z := r.add (((sc_low n p).mono (by omega)).mul a)
    refine ⟨by omega,b,(z.mono (by omega)).sub ((sc_low _ _).mul _),?_⟩
    by_cases e : a = 0
    · simpa only [e,zero_mul,add_zero,sub_zero] using s
    exact nonzero_top (by omega) z (by omega) (by omega) e

end ModularTime.Harmonics

