import Swirl

/- **From the first equations to Einstein's equations.** Mixed second derivatives agree if they are continuous. With this a metric on the axis directions, with a potential and with a function `γ` that obeys two first-order equations, gives a spacetime in four dimensions with vanishing Ricci tensor. -/
namespace Crosswise
open Curvature Swirl
open Filter Topology

/-- **Mixed second derivatives agree.** -/
theorem cross {f f0 f1 a b : ℝ → ℝ → ℝ} (hf : Two f f0 f1) (ha : ∀ t r, 0 < r → HasDerivAt (fun s => f0 t s) (a t r) r) (hb : ∀ t r, 0 < r → HasDerivAt (fun s => f1 s r) (b t r) t)
    (ca : ∀ t r, 0 < r → ContinuousAt (fun p : ℝ × ℝ => a p.1 p.2) (t, r)) (cb : ∀ t r, 0 < r → ContinuousAt (fun p : ℝ × ℝ => b p.1 p.2) (t, r)) {t r : ℝ} (hr : 0 < r) : a t r = b t r := by
  have key : ∀ h : ℝ, 0 < h → ∃ p q : ℝ × ℝ, dist p (t, r) < h ∧ dist q (t, r) < h ∧ a p.1 p.2 = b q.1 q.2 := fun h h0 => by
    have ht : t < t + h := by linarith
    have hr' : r < r + h := by linarith
    have mean : ∀ {φ φ' : ℝ → ℝ} {x : ℝ}, (∀ y, x ≤ y → HasDerivAt φ (φ' y) y) → ∃ y, x < y ∧ y < x + h ∧ φ (x + h) - φ x = h * φ' y := fun {φ φ' x} d => by
      obtain ⟨y, ⟨y1, y2⟩, e⟩ := exists_hasDerivAt_eq_slope φ φ' (by linarith : x < x + h) (fun y hy => (d y hy.1).continuousAt.continuousWithinAt) (fun y hy => d y hy.1.le)
      refine ⟨y, y1, y2, ?_⟩
      rw [e, add_sub_cancel_left, mul_div_cancel₀ _ h0.ne']
    obtain ⟨s, s1, s2, es⟩ := mean (φ := fun s => f s (r + h) - f s r) (φ' := fun s => f0 s (r + h) - f0 s r) (x := t) fun y _ => ((hf y (r + h) (by linarith)).1).fun_sub (hf y r hr).1
    obtain ⟨q, q1, q2, eq⟩ := mean (φ := fun q => f0 s q) (φ' := fun q => a s q) (x := r) fun y hy => ha s y (by linarith)
    obtain ⟨q', q1', q2', eq'⟩ := mean (φ := fun q => f (t + h) q - f t q) (φ' := fun q => f1 (t + h) q - f1 t q) (x := r) fun y hy => ((hf (t + h) y (by linarith)).2).fun_sub (hf t y (by linarith)).2
    obtain ⟨s', s1', s2', es'⟩ := mean (φ := fun s => f1 s q') (φ' := fun s => b s q') (x := t) fun y _ => hb y q' (by linarith)
    refine ⟨(s, q), (s', q'), ?_, ?_, ?_⟩
    · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      constructor <;> constructor <;> simp only <;> linarith
    · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      constructor <;> constructor <;> simp only <;> linarith
    · have : h * (h * a s q) = h * (h * b s' q') := by
        rw [← eq, ← es', ← es, ← eq']
        ring
      exact mul_left_cancel₀ h0.ne' (mul_left_cancel₀ h0.ne' this)
  by_contra ne
  have e0 : 0 < |a t r - b t r| / 2 := by have := abs_pos.mpr (sub_ne_zero.mpr ne); linarith
  obtain ⟨d1, p1, h1⟩ := Metric.continuousAt_iff.mp (ca t r hr) _ e0
  obtain ⟨d2, p2, h2⟩ := Metric.continuousAt_iff.mp (cb t r hr) _ e0
  obtain ⟨p, q, hp, hq, e⟩ := key (min d1 d2) (lt_min p1 p2)
  have k1 := h1 (hp.trans_le (min_le_left _ _))
  have k2 := h2 (hq.trans_le (min_le_right _ _))
  rw [Real.dist_eq, abs_sub_comm] at k1
  rw [Real.dist_eq] at k2
  have : |a t r - b t r| ≤ |a t r - a p.1 p.2| + |b q.1 q.2 - b t r| := by
    rw [e]
    exact abs_sub_le _ _ _
  simp only at k1 k2
  linarith

/-- A function of the time and the distance that is smooth away from the axis. -/
def Smooth (F : ℝ → ℝ → ℝ) : Prop := ∀ t r, 0 < r → ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2) (t, r)

/-- Its two derivatives. -/
noncomputable def dt (F : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := deriv (fun s => F s r) t
noncomputable def dr (F : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := deriv (fun s => F t s) r

variable {F G : ℝ → ℝ → ℝ}

theorem Smooth.whole (h : Smooth F) {t r : ℝ} (hr : 0 < r) : DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (t, r) := (h t r hr).differentiableAt (by simp)

theorem Smooth.two' (h : Smooth F) {t r : ℝ} (hr : 0 < r) : HasDerivAt (fun s => F s r) (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (t, r) (1, 0)) t ∧ HasDerivAt (fun s => F t s) (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (t, r) (0, 1)) r := by
  have d := (h.whole (t := t) hr).hasFDerivAt
  constructor
  · exact d.comp_hasDerivAt (f := fun s => ((s, r) : ℝ × ℝ)) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))
  · exact d.comp_hasDerivAt (f := fun s => ((t, s) : ℝ × ℝ)) r ((hasDerivAt_const r t).prodMk (hasDerivAt_id r))

/-- **A smooth function has its two derivatives, and they are smooth.** -/
theorem Smooth.two (h : Smooth F) : Two F (dt F) (dr F) := fun _ _ hr => ⟨(h.two' hr).1.differentiableAt.hasDerivAt, (h.two' hr).2.differentiableAt.hasDerivAt⟩

theorem Smooth.along (h : Smooth F) (v : ℝ × ℝ) : Smooth fun t r => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (t, r) v := fun t r hr => by
  have : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (t, r) := (h t r hr).fderiv_right (by simp)
  exact this.clm_apply contDiffAt_const

theorem Smooth.congr (h : Smooth F) (e : ∀ t r, 0 < r → G t r = F t r) : Smooth G := fun t r hr => by
  refine (h t r hr).congr_of_eventuallyEq ?_
  have : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, r), 0 < p.2 := continuousAt_snd.eventually (lt_mem_nhds hr)
  filter_upwards [this] with p hp using e _ _ hp

theorem Smooth.dt (h : Smooth F) : Smooth (dt F) := (h.along (1, 0)).congr fun _ _ hr => (h.two' hr).1.deriv
theorem Smooth.dr (h : Smooth F) : Smooth (dr F) := (h.along (0, 1)).congr fun _ _ hr => (h.two' hr).2.deriv
theorem Smooth.continuous (h : Smooth F) (t r : ℝ) (hr : 0 < r) : ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (t, r) := (h t r hr).continuousAt

theorem Smooth.mixed (h : Smooth F) {t r : ℝ} (hr : 0 < r) : Crosswise.dr (Crosswise.dt F) t r = Crosswise.dt (Crosswise.dr F) t r :=
  cross h.two (fun t r hr => (h.dt.two t r hr).2) (fun t r hr => (h.dr.two t r hr).1) h.dt.dr.continuous h.dr.dt.continuous hr

theorem smooth_const (c : ℝ) : Smooth fun _ _ => c := fun _ _ _ => contDiffAt_const
theorem smooth_time : Smooth fun t _ => t := fun _ _ _ => contDiffAt_fst
theorem smooth_far : Smooth fun _ r => r := fun _ _ _ => contDiffAt_snd
theorem Smooth.add (hF : Smooth F) (hG : Smooth G) : Smooth fun t r => F t r + G t r := fun t r hr => (hF t r hr).add (hG t r hr)
theorem Smooth.sub (hF : Smooth F) (hG : Smooth G) : Smooth fun t r => F t r - G t r := fun t r hr => (hF t r hr).sub (hG t r hr)
theorem Smooth.mul (hF : Smooth F) (hG : Smooth G) : Smooth fun t r => F t r * G t r := fun t r hr => (hF t r hr).mul (hG t r hr)
theorem Smooth.div (hF : Smooth F) (hG : Smooth G) (n : ∀ t r, 0 < r → G t r ≠ 0) : Smooth fun t r => F t r / G t r := fun t r hr => (hF t r hr).div (hG t r hr) (n t r hr)
theorem Smooth.sqrt (hF : Smooth F) (n : ∀ t r, 0 < r → F t r ≠ 0) : Smooth fun t r => √(F t r) := fun t r hr => (hF t r hr).sqrt (n t r hr)
theorem Smooth.log (hF : Smooth F) (n : ∀ t r, 0 < r → F t r ≠ 0) : Smooth fun t r => Real.log (F t r) := fun t r hr => (hF t r hr).log (n t r hr)
theorem Smooth.exp (hF : Smooth F) : Smooth fun t r => Real.exp (F t r) := fun t r hr => (hF t r hr).exp

section waves
variable {H χ A T γ : ℝ → ℝ → ℝ}

/-- The two derivatives of the function `A`, from the metric on the axis directions. -/
noncomputable def shiftT (H χ : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := r * Real.exp (2 * H t r) * dr χ t r
noncomputable def shiftR (H χ : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := r * Real.exp (2 * H t r) * dt χ t r

/-- The first equations: the potentials `A` and `T` and the function `γ`. -/
structure First (H χ A T γ : ℝ → ℝ → ℝ) : Prop where
  height : Smooth H
  slope : Smooth χ
  shift : Two A (shiftT H χ) (shiftR H χ)
  other : Two T (fun t r => r * dr H t r - χ t r * shiftT H χ t r) (fun t r => r * dt H t r - χ t r * shiftR H χ t r)
  rate : Two γ (fun t r => r * (dt H t r * dr H t r + Real.exp (2 * H t r) * (dt χ t r * dr χ t r))) (fun t r => r / 2 * (dt H t r ^ 2 + dr H t r ^ 2 + Real.exp (2 * H t r) * (dt χ t r ^ 2 + dr χ t r ^ 2)))

/-- The parts of the spacetime. -/
noncomputable def parts (H χ A γ : ℝ → ℝ → ℝ) : Parts where
  H := H
  P := dt H
  Q := dr H
  R := dt (dt H)
  W := dr (dt H)
  U := dr (dr H)
  A := A
  B := shiftT H χ
  C := shiftR H χ
  I := dt (shiftT H χ)
  J := dr (shiftT H χ)
  K := dr (shiftR H χ)
  γ := γ

theorem double (h : Smooth H) : Smooth fun t r => Real.exp (2 * H t r) := ((smooth_const 2).mul h).exp
theorem shiftT_smooth (h : Smooth H) (k : Smooth χ) : Smooth (shiftT H χ) := (smooth_far.mul (double h)).mul k.dr
theorem shiftR_smooth (h : Smooth H) (k : Smooth χ) : Smooth (shiftR H χ) := (smooth_far.mul (double h)).mul k.dt

theorem double_two (h : Smooth H) : Two (fun t r => Real.exp (2 * H t r)) (fun t r => Real.exp (2 * H t r) * (2 * dt H t r)) (fun t r => Real.exp (2 * H t r) * (2 * dr H t r)) := fun t r hr =>
  ⟨((h.two t r hr).1.const_mul 2).exp, ((h.two t r hr).2.const_mul 2).exp⟩

theorem shiftT_two (h : Smooth H) (k : Smooth χ) : Two (shiftT H χ) (fun t r => r * Real.exp (2 * H t r) * (2 * dt H t r * dr χ t r + dt (dr χ) t r)) (fun t r => Real.exp (2 * H t r) * dr χ t r + r * Real.exp (2 * H t r) * (2 * dr H t r * dr χ t r + dr (dr χ) t r)) := fun t r hr => by
  obtain ⟨a, b⟩ := double_two h t r hr
  obtain ⟨c, d⟩ := k.dr.two t r hr
  exact ⟨((a.const_mul r).fun_mul c).congr_deriv (by ring), (((hasDerivAt_id r).fun_mul b).fun_mul d).congr_deriv (by simp only [id]; ring)⟩

theorem shiftR_two (h : Smooth H) (k : Smooth χ) : Two (shiftR H χ) (fun t r => r * Real.exp (2 * H t r) * (2 * dt H t r * dt χ t r + dt (dt χ) t r)) (fun t r => Real.exp (2 * H t r) * dt χ t r + r * Real.exp (2 * H t r) * (2 * dr H t r * dt χ t r + dr (dt χ) t r)) := fun t r hr => by
  obtain ⟨a, b⟩ := double_two h t r hr
  obtain ⟨c, d⟩ := k.dt.two t r hr
  exact ⟨((a.const_mul r).fun_mul c).congr_deriv (by ring), (((hasDerivAt_id r).fun_mul b).fun_mul d).congr_deriv (by simp only [id]; ring)⟩

/-- The equation for the slope: the potential `A` exists. -/
theorem First.shift_cross (w : First H χ A T γ) {t r : ℝ} (hr : 0 < r) : dr (shiftT H χ) t r = dt (shiftR H χ) t r := by
  have a := shiftT_smooth w.height w.slope
  have b := shiftR_smooth w.height w.slope
  exact cross w.shift (fun t r hr => (a.two t r hr).2) (fun t r hr => (b.two t r hr).1) a.dr.continuous b.dt.continuous hr

/-- The equation for the height: the potential `T` exists. -/
theorem First.other_cross (w : First H χ A T γ) {t r : ℝ} (hr : 0 < r) : dr H t r + r * dr (dr H) t r - (dr χ t r * shiftT H χ t r + χ t r * dr (shiftT H χ) t r) = r * dt (dt H) t r - (dt χ t r * shiftR H χ t r + χ t r * dt (shiftR H χ) t r) := by
  have a := shiftT_smooth w.height w.slope
  have b := shiftR_smooth w.height w.slope
  have x := (smooth_far.mul w.height.dr).sub (w.slope.mul a)
  have y := (smooth_far.mul w.height.dt).sub (w.slope.mul b)
  have c := cross w.other (fun t r hr => (x.two t r hr).2) (fun t r hr => (y.two t r hr).1) x.dr.continuous y.dt.continuous (t := t) hr
  have x' := (((hasDerivAt_id r).fun_mul (w.height.dr.two t r hr).2).fun_sub ((w.slope.two t r hr).2.fun_mul (a.two t r hr).2)).unique (x.two t r hr).2
  have y' := (((w.height.dt.two t r hr).1.const_mul r).fun_sub ((w.slope.two t r hr).1.fun_mul (b.two t r hr).1)).unique (y.two t r hr).1
  rw [← x', ← y'] at c
  simpa using c

/-- **The first equations give a wave with both polarizations.** -/
theorem First.wave (w : First H χ A T γ) : (parts H χ A γ).Wave := by
  have a := shiftT_smooth w.height w.slope
  have b := shiftR_smooth w.height w.slope
  have small : ∀ t r, Real.exp (-H t r) ^ 2 * Real.exp (2 * H t r) = 1 := fun t r => by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
    push_cast
    ring
  refine ⟨w.height.two, w.height.dt.two, ?_, w.shift, a.two, ?_, ?_, ?_, ?_⟩
  · intro t r hr
    refine ⟨((w.height.dr.two t r hr).1).congr_deriv (w.height.mixed hr).symm, (w.height.dr.two t r hr).2⟩
  · intro t r hr
    exact ⟨((b.two t r hr).1).congr_deriv (w.shift_cross hr).symm, (b.two t r hr).2⟩
  · intro t r hr
    have r0 := hr.ne'
    have s := small t r
    refine ⟨((w.rate t r hr).1).congr_deriv ?_, ((w.rate t r hr).2).congr_deriv ?_⟩
    · simp only [parts, Parts.c, Parts.ct, Parts.h, Parts.ht, Parts.hr, Parts.at', Parts.ar, Parts.small, Jet.add_f, Jet.mul_f, Jet.exp_f, Jet.neg_f, Jet.far_f, Jet.near_f, shiftT, shiftR]
      field_simp
      linear_combination (-(Real.exp (2 * H t r) * dt χ t r * dr χ t r)) * s
    · simp only [parts, Parts.c, Parts.cr, Parts.h, Parts.ht, Parts.hr, Parts.at', Parts.ar, Parts.small, Jet.add_f, Jet.mul_f, Jet.exp_f, Jet.neg_f, Jet.far_f, Jet.near_f, Jet.num_f, shiftT, shiftR]
      field_simp
      linear_combination (-(Real.exp (2 * H t r) * (dt χ t r ^ 2 + dr χ t r ^ 2))) * s
  · intro t r hr
    have r0 := hr.ne'
    have s := small t r
    have c := w.other_cross hr (t := t)
    rw [w.shift_cross hr] at c
    simp only [parts]
    have e : Real.exp (-H t r) ^ 2 / r ^ 2 * (shiftT H χ t r ^ 2 - shiftR H χ t r ^ 2) = (dr χ t r * shiftT H χ t r - dt χ t r * shiftR H χ t r) / r := by
      simp only [shiftT, shiftR]
      generalize Real.exp (2 * H t r) = E at s
      generalize Real.exp (-H t r) = S at s
      field_simp
      linear_combination (E * (dr χ t r ^ 2 - dt χ t r ^ 2)) * s
    rw [e]
    field_simp
    linear_combination -c
  · intro t r hr
    have r0 := hr.ne'
    simp only [parts]
    rw [((shiftT_two w.height w.slope t r hr).1.unique ((a.two t r hr).1)).symm, ((shiftR_two w.height w.slope t r hr).2.unique ((b.two t r hr).2)).symm]
    simp only [shiftT, shiftR, w.slope.mixed hr]
    field_simp
    ring

/-- **The spacetime solves Einstein's equations.** -/
theorem First.empty (w : First H χ A T γ) (j k : Fin 4) (x : Fin 4 → ℝ) (hx : 0 < x 1) : ricci (parts H χ A γ).metric j k x = 0 := Parts.empty w.wave j k x hx
end waves

#print axioms cross
#print axioms Smooth.whole
#print axioms Smooth.two'
#print axioms Smooth.two
#print axioms Smooth.along
#print axioms Smooth.congr
#print axioms Smooth.dt
#print axioms Smooth.dr
#print axioms Smooth.continuous
#print axioms Smooth.mixed
#print axioms smooth_const
#print axioms smooth_time
#print axioms smooth_far
#print axioms Smooth.add
#print axioms Smooth.sub
#print axioms Smooth.mul
#print axioms Smooth.div
#print axioms Smooth.sqrt
#print axioms Smooth.log
#print axioms Smooth.exp
#print axioms double
#print axioms shiftT_smooth
#print axioms shiftR_smooth
#print axioms double_two
#print axioms shiftT_two
#print axioms shiftR_two
#print axioms First.shift_cross
#print axioms First.other_cross
#print axioms First.wave
#print axioms First.empty
end Crosswise
