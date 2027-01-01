import Bodyinside

/- **A moving clock inside of a black hole falls behind, as relativity says.**

A body moves along the tube inside of a black hole. It has the fixed momentum `k`, and because the tube gets longer its speed goes down. The body is also a clock: it has inner levels `P j`, and the inner energy is part of the mass, so each level has its own mass `m j`. By relativity its energy is `√(m ^ 2 + k ^ 2 / a ^ 2)`, and in the pace in which the sphere shrinks evenly it is this number divided by `a` (`cost`, `as_known`).

By the theorem of `Timeinside` there are states without time in which the sizes of space leave the body in the state that Schrödinger's equation gives. Here this state is written out. Each level only turns, by its energy added up along the path (`shows_own_time`).

What the clock shows is the phase between two levels. It goes on by the difference of the two masses times a pace (`gap`, `phase_gap`). This pace lies between `√(1 - v ^ 2) / a` for the one mass and for the other, where `v` is the speed of the body (`between`, `as_relativity`). `1 / a` is the pace of the proper time of a body at rest, and `√(1 - v ^ 2)` is the slowing that relativity gives for a moving clock. So the moving clock falls behind a clock at rest (`behind`). If the inner energy is small compared with the mass, the two limits are almost the same.

So different bodies in such states show different times. The slowing is a property of the energy `√(m ^ 2 + k ^ 2 / a ^ 2)` that was put in. What the theorem adds is that the state without time follows the story of this energy.

What this does not show. The energy of the moving body is taken from relativity. The body is spread evenly along the tube, and its momentum is sharp. The limits of `Timeinside` hold here too. -/
namespace Movinginside
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Timeinside Bodyinside Topology

/-- The size of the sphere, zero after the end. -/
noncomputable def left (r s : ℝ) : ℝ := max (r - s) 0

/-- **The energy of a moving body**, in the pace in which the sphere shrinks evenly. The body has the mass `m` and the fixed momentum `k` along the tube. The stretched length divides the momentum, so the energy is `√(m ^ 2 + k ^ 2 / a ^ 2) / a` (`as_known`). -/
noncomputable def cost (r m k s c : ℝ) : ℝ := √(left r s) * (√(m ^ 2 * c + k ^ 2 * left r s) * c⁻¹)

/-- The energy by the clock of a body at rest. -/
noncomputable def energy (r m k s c : ℝ) : ℝ := √(m ^ 2 + k ^ 2 * pace r s c ^ 2)

theorem left_nonneg (r s : ℝ) : 0 ≤ left r s := le_max_right _ _

theorem root_left (r s : ℝ) : √(left r s) = √(r - s) := by
  rcases le_total 0 (r - s) with h | h
  · rw [left, max_eq_left h]
  · rw [left, max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]

theorem as_known {r m k s c : ℝ} (c0 : 0 < c) : cost r m k s c = pace r s c * energy r m k s c := by
  have s0 : 0 < √c := Real.sqrt_pos.mpr c0
  have e : √c * √c = c := Real.mul_self_sqrt c0.le
  have p2 : pace r s c ^ 2 = left r s / c := by
    rw [pace, div_pow, Real.sq_sqrt c0.le, ← root_left, Real.sq_sqrt (left_nonneg r s)]
  have q : m ^ 2 + k ^ 2 * pace r s c ^ 2 = (m ^ 2 * c + k ^ 2 * left r s) / c := by
    rw [p2]
    field_simp
  rw [cost, energy, q, Real.sqrt_div' _ c0.le, pace, root_left, div_mul_div_comm, e]
  ring

section slopes
variable {m k b c : ℝ}

theorem under_pos (m0 : 0 < m) (b0 : 0 ≤ b) (c0 : 0 < c) : 0 < m ^ 2 * c + k ^ 2 * b := by positivity

theorem under_slope : HasDerivAt (fun c => m ^ 2 * c + k ^ 2 * b) (m ^ 2) c := by
  simpa using ((hasDerivAt_id c).const_mul (m ^ 2)).add_const (k ^ 2 * b)

theorem first (m0 : 0 < m) (b0 : 0 ≤ b) (c0 : 0 < c) :
    HasDerivAt (fun c => √(m ^ 2 * c + k ^ 2 * b) * c⁻¹) (m ^ 2 / 2 * (√(m ^ 2 * c + k ^ 2 * b))⁻¹ * c⁻¹ - √(m ^ 2 * c + k ^ 2 * b) * (c ^ 2)⁻¹) c := by
  have X := under_pos (k := k) m0 b0 c0
  refine ((under_slope.sqrt X.ne').mul (hasDerivAt_inv c0.ne')).congr_deriv ?_
  have := Real.sqrt_pos.mpr X
  field_simp
  ring

theorem second (m0 : 0 < m) (b0 : 0 ≤ b) (c0 : 0 < c) :
    HasDerivAt (fun c => m ^ 2 / 2 * (√(m ^ 2 * c + k ^ 2 * b))⁻¹ * c⁻¹ - √(m ^ 2 * c + k ^ 2 * b) * (c ^ 2)⁻¹)
      (-(m ^ 4 / 4 * ((m ^ 2 * c + k ^ 2 * b) * √(m ^ 2 * c + k ^ 2 * b))⁻¹ * c⁻¹) - m ^ 2 * (√(m ^ 2 * c + k ^ 2 * b))⁻¹ * (c ^ 2)⁻¹ + 2 * √(m ^ 2 * c + k ^ 2 * b) * (c ^ 3)⁻¹) c := by
  have X := under_pos (k := k) m0 b0 c0
  have R := Real.sqrt_pos.mpr X
  have q : √(m ^ 2 * c + k ^ 2 * b) ^ 2 = m ^ 2 * c + k ^ 2 * b := Real.sq_sqrt X.le
  have a := under_slope.sqrt X.ne'
  have i := a.inv R.ne'
  have sq := (hasDerivAt_pow 2 c).inv (by positivity : c ^ 2 ≠ 0)
  refine (((i.const_mul (m ^ 2 / 2)).mul (hasDerivAt_inv c0.ne')).sub (a.mul sq)).congr_deriv ?_
  simp only [Pi.inv_apply]
  rw [q]
  generalize m ^ 2 * c + k ^ 2 * b = Y at *
  have hY : Y = √Y ^ 2 := q.symm
  field_simp
  ring

end slopes

/-- **A moving clock goes slower.** Two masses `m` and `m'` of the same body differ in energy by `m - m'` times this pace. -/
noncomputable def slowed (r m m' k s c : ℝ) : ℝ := pace r s c * ((m + m') / (energy r m k s c + energy r m' k s c))

theorem energy_pos {r m k s c : ℝ} (m0 : 0 < m) : 0 < energy r m k s c := Real.sqrt_pos.mpr (by positivity)

theorem pace_nonneg (r s c : ℝ) : 0 ≤ pace r s c := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem gap {r m m' k s c : ℝ} (m0 : 0 < m) (m0' : 0 < m') (c0 : 0 < c) : cost r m k s c - cost r m' k s c = (m - m') * slowed r m m' k s c := by
  have e := energy_pos (r := r) (k := k) (s := s) (c := c) m0
  have e' := energy_pos (r := r) (k := k) (s := s) (c := c) m0'
  have q : energy r m k s c ^ 2 = m ^ 2 + k ^ 2 * pace r s c ^ 2 := Real.sq_sqrt (by positivity)
  have q' : energy r m' k s c ^ 2 = m' ^ 2 + k ^ 2 * pace r s c ^ 2 := Real.sq_sqrt (by positivity)
  rw [as_known c0, as_known c0, slowed]
  field_simp
  have : (energy r m k s c - energy r m' k s c) * (energy r m k s c + energy r m' k s c) = (m - m') * (m + m') := by linear_combination q - q'
  linear_combination pace r s c * this

/-- **This is the slowing that relativity gives.** A body with the mass `m` and the momentum `k / a` has the speed `v = (k / a) / E`. Its own clock goes by `m / E = √(1 - v ^ 2)` in a unit of the time of a body at rest. -/
theorem as_relativity {r m k s c : ℝ} (m0 : 0 < m) : m / energy r m k s c = √(1 - (k * pace r s c / energy r m k s c) ^ 2) := by
  have e := energy_pos (r := r) (k := k) (s := s) (c := c) m0
  have q : energy r m k s c ^ 2 = m ^ 2 + k ^ 2 * pace r s c ^ 2 := Real.sq_sqrt (by positivity)
  have : 1 - (k * pace r s c / energy r m k s c) ^ 2 = (m / energy r m k s c) ^ 2 := by
    field_simp
    linear_combination q
  rw [this, Real.sqrt_sq (div_nonneg m0.le e.le)]

theorem grows {r m m' k s c : ℝ} (m0' : 0 < m') (le : m' ≤ m) : m' * energy r m k s c ≤ m * energy r m' k s c := by
  have m0 := m0'.trans_le le
  have q : energy r m k s c ^ 2 = m ^ 2 + k ^ 2 * pace r s c ^ 2 := Real.sq_sqrt (by positivity)
  have q' : energy r m' k s c ^ 2 = m' ^ 2 + k ^ 2 * pace r s c ^ 2 := Real.sq_sqrt (by positivity)
  have e := energy_pos (r := r) (k := k) (s := s) (c := c) m0
  have e' := energy_pos (r := r) (k := k) (s := s) (c := c) m0'
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, mul_pow, q, q']
  have : m' ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ m0'.le le 2
  nlinarith [mul_nonneg (sub_nonneg.mpr this) (by positivity : 0 ≤ k ^ 2 * pace r s c ^ 2)]

/-- The pace of the clock lies between the paces that relativity gives for the two masses. If the inner energy is small compared with the mass, the two are almost the same. -/
theorem between {r m m' k s c : ℝ} (m0' : 0 < m') (le : m' ≤ m) :
    pace r s c * (m' / energy r m' k s c) ≤ slowed r m m' k s c ∧ slowed r m m' k s c ≤ pace r s c * (m / energy r m k s c) := by
  have m0 := m0'.trans_le le
  have e := energy_pos (r := r) (k := k) (s := s) (c := c) m0
  have e' := energy_pos (r := r) (k := k) (s := s) (c := c) m0'
  have g := grows (r := r) (k := k) (s := s) (c := c) m0' le
  refine ⟨mul_le_mul_of_nonneg_left ?_ (pace_nonneg _ _ _), mul_le_mul_of_nonneg_left ?_ (pace_nonneg _ _ _)⟩
  · rw [div_le_div_iff₀ e' (add_pos e e')]
    linarith
  · rw [div_le_div_iff₀ (add_pos e e') e]
    linarith

/-- **A moving clock falls behind a clock at rest**, as long as the sphere has not shrunk to nothing. -/
theorem behind {r m k s c : ℝ} (m0 : 0 < m) (k0 : k ≠ 0) (c0 : 0 < c) (sr : s < r) : pace r s c * (m / energy r m k s c) < pace r s c := by
  have p : 0 < pace r s c := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr sr)) (Real.sqrt_pos.mpr c0)
  have e := energy_pos (r := r) (k := k) (s := s) (c := c) m0
  refine mul_lt_of_lt_one_right p ((div_lt_one e).mpr ?_)
  rw [energy, Real.lt_sqrt m0.le]
  have : 0 < k ^ 2 * pace r s c ^ 2 := by positivity
  linarith

theorem left_cont (r : ℝ) : Continuous (left r) := by unfold left; fun_prop

theorem cost_cont (r m k : ℝ) {n x : ℝ} (p : 0 < n + x) : ContinuousAt (fun x => cost r m k x (n + x)) x := by
  have l : Continuous (left r) := left_cont r
  unfold cost
  refine ContinuousAt.mul (by fun_prop) (ContinuousAt.mul (by fun_prop) (ContinuousAt.inv₀ (by fun_prop) p.ne'))

/-- The phase of one level: its energy, added up along the path `c = n + s`. -/
noncomputable def phase (r m k n s : ℝ) : ℝ := ∫ x in (0 : ℝ)..s, cost r m k x (n + x)

theorem phase_moves (r m k : ℝ) {n s : ℝ} (n0 : 0 < n) (s0 : 0 ≤ s) : HasDerivAt (phase r m k n) (cost r m k s (n + s)) s := by
  have me : Measurable fun x => cost r m k x (n + x) := by
    have l : Measurable (left r) := (left_cont r).measurable
    unfold cost
    fun_prop
  refine intervalIntegral.integral_hasDerivAt_right (ContinuousOn.intervalIntegrable fun x hx => ?_) me.stronglyMeasurable.stronglyMeasurableAtFilter (cost_cont r m k (by linarith))
  rw [uIcc_of_le s0] at hx
  exact (cost_cont r m k (by linarith [hx.1])).continuousWithinAt

/-- **The time of a moving clock.** The phase between two levels of the body goes on by the difference of their masses times the added up pace `slowed`. -/
theorem phase_gap {r m m' k n s : ℝ} (m0 : 0 < m) (m0' : 0 < m') (n0 : 0 < n) (s0 : 0 ≤ s) :
    phase r m k n s - phase r m' k n s = (m - m') * ∫ x in (0 : ℝ)..s, slowed r m m' k x (n + x) := by
  have i : ∀ m, IntervalIntegrable (fun x => cost r m k x (n + x)) volume 0 s := fun m => ContinuousOn.intervalIntegrable fun x hx => by
    rw [uIcc_of_le s0] at hx
    exact (cost_cont r m k (by linarith [hx.1])).continuousWithinAt
  rw [phase, phase, ← intervalIntegral.integral_sub (i m) (i m'), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le s0] at hx
  exact gap m0 m0' (by linarith [hx.1])

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {ι : Type*} [Fintype ι]

/-- The energy of a moving body with the masses `m j`. Its inner energy is part of its mass, so each level `P j` has its own mass. -/
noncomputable def moving (r k : ℝ) (m : ι → ℝ) (P : ι → W →L[ℂ] W) (s c : ℝ) : W →L[ℂ] W := ∑ j, cost r (m j) k s c • P j

theorem within (r k : ℝ) {m : ι → ℝ} (m0 : ∀ j, 0 < m j) {P : ι → W →L[ℂ] W} (hP : ∀ j, adjoint (P j) = P j) :
    Within (moving r k m P)
      (fun s c => ∑ j, (√(left r s) * (m j ^ 2 / 2 * (√(m j ^ 2 * c + k ^ 2 * left r s))⁻¹ * c⁻¹ - √(m j ^ 2 * c + k ^ 2 * left r s) * (c ^ 2)⁻¹)) • P j)
      (fun s c => ∑ j, (√(left r s) * (-(m j ^ 4 / 4 * ((m j ^ 2 * c + k ^ 2 * left r s) * √(m j ^ 2 * c + k ^ 2 * left r s))⁻¹ * c⁻¹) - m j ^ 2 * (√(m j ^ 2 * c + k ^ 2 * left r s))⁻¹ * (c ^ 2)⁻¹ + 2 * √(m j ^ 2 * c + k ^ 2 * left r s) * (c ^ 3)⁻¹)) • P j) := by
  have real : ∀ (x : ℝ) (A : W →L[ℂ] W), adjoint A = A → adjoint (x • A) = x • A := fun x A h => by
    rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, h]
  have lc : Continuous fun p : ℝ × ℝ => left r p.1 := (left_cont r).comp continuous_fst
  have pos : ∀ j, ∀ p ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), 0 < m j ^ 2 * p.2 + k ^ 2 * left r p.1 := fun j p hp => under_pos (m0 j) (left_nonneg _ _) hp.2
  have X : ∀ j, ContinuousOn (fun p : ℝ × ℝ => m j ^ 2 * p.2 + k ^ 2 * left r p.1) (univ ×ˢ Ioi (0 : ℝ)) := fun j => by fun_prop
  have R : ∀ j, ContinuousOn (fun p : ℝ × ℝ => √(m j ^ 2 * p.2 + k ^ 2 * left r p.1)) (univ ×ˢ Ioi (0 : ℝ)) := fun j => (X j).sqrt
  have Ri : ∀ j, ContinuousOn (fun p : ℝ × ℝ => (√(m j ^ 2 * p.2 + k ^ 2 * left r p.1))⁻¹) (univ ×ˢ Ioi (0 : ℝ)) := fun j => (R j).inv₀ fun p hp => (Real.sqrt_pos.mpr (pos j p hp)).ne'
  have c1 : ContinuousOn (fun p : ℝ × ℝ => p.2⁻¹) (univ ×ˢ Ioi (0 : ℝ)) := continuousOn_snd.inv₀ fun p hp => (show 0 < p.2 from hp.2).ne'
  have cn : ∀ n : ℕ, ContinuousOn (fun p : ℝ × ℝ => (p.2 ^ n)⁻¹) (univ ×ˢ Ioi (0 : ℝ)) := fun n => (continuousOn_snd.pow n).inv₀ fun p hp => (pow_pos (show 0 < p.2 from hp.2) n).ne'
  have L : ContinuousOn (fun p : ℝ × ℝ => √(left r p.1)) (univ ×ˢ Ioi (0 : ℝ)) := lc.sqrt.continuousOn
  refine ⟨?_, ?_, ?_, fun s c c0 => ?_, fun s c c0 => ?_, fun s c _ => ?_⟩
  · exact continuousOn_finset_sum _ fun j _ => (L.mul ((R j).mul c1)).smul continuousOn_const
  · exact continuousOn_finset_sum _ fun j _ => (L.mul (((continuousOn_const.mul (Ri j)).mul c1).sub ((R j).mul (cn 2)))).smul continuousOn_const
  · exact continuousOn_finset_sum _ fun j _ => (L.mul ((((continuousOn_const.mul (((X j).mul (R j)).inv₀ fun p hp => (mul_pos (pos j p hp) (Real.sqrt_pos.mpr (pos j p hp))).ne')).mul c1).neg.sub ((continuousOn_const.mul (Ri j)).mul (cn 2))).add ((continuousOn_const.mul (R j)).mul (cn 3)))).smul continuousOn_const
  · exact HasDerivAt.fun_sum fun j _ => ((first (m0 j) (left_nonneg r s) c0).const_mul _).smul_const (P j)
  · exact HasDerivAt.fun_sum fun j _ => ((second (m0 j) (left_nonneg r s) c0).const_mul _).smul_const (P j)
  · rw [moving, map_sum]
    exact Finset.sum_congr rfl fun j _ => real _ _ (hP j)

/-- **A moving clock inside of a black hole shows its own proper time.** In states without time the sizes of space leave the body in the state in which each level has turned by its energy, added up along the known inside of the hole. With `phase_gap`, `between` and `as_relativity` the phase between two levels shows the proper time of the moving body. The error falls like one over `κ`. -/
theorem shows_own_time {r k T c₀ c₁ : ℝ} (T0 : 0 < T) (c0 : 0 < c₀) (c01 : c₀ ≤ c₁) {m : ι → ℝ} (m0 : ∀ j, 0 < m j)
    {P : ι → W →L[ℂ] W} (hP : ∀ j, adjoint (P j) = P j) (same : ∀ j x, P j (P j x) = P j x) (apart : ∀ i j, i ≠ j → ∀ x, P i (P j x) = 0) (all : ∀ x, ∑ j, P j x = x)
    {ξ ξ₁ ξ₂ : ℝ → W} (ξc : Continuous ξ₂) (dξ : ∀ c, HasDerivAt ξ (ξ₁ c) c) (dξ₁ : ∀ c, HasDerivAt ξ₁ (ξ₂ c) c) :
    ∃ φ : ℝ → ℝ → W, (∀ n, c₀ ≤ n → ∀ s, 0 ≤ s → φ s (n + s) = ∑ j, turn (-phase r (m j) k n s) • P j (ξ n)) ∧
      ∃ C κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∃ Ψ G : ℝ → ℝ → W, Timeless κ (moving r k m P) T c₀ c₁ Ψ G ∧
        (∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖turn (-(κ * (c + s))) • Ψ s c - φ s c‖ ^ 2) ≤ C / κ ^ 2 ∧
        ∀ t ∈ Ioc 0 T, ∫ c in c₀..c₁, ‖turn (-(κ * (c + t))) • ((Complex.I * κ)⁻¹ • G t c) - φ t c‖ ^ 2 ≤ C / κ ^ 2 := by
  have w := within r k m0 hP
  obtain ⟨φ, -, start, law, -, rest⟩ := w.time T0 c0 c01 ξc dξ dξ₁
  refine ⟨φ, fun n hn s hs => ?_, rest⟩
  have n0 := c0.trans_le hn
  refine together (A := fun s => moving r k m P s (n + s)) (y := fun s => φ s (n + s)) (z := fun s => ∑ j, turn (-phase r (m j) k n s) • P j (ξ n)) (T := s)
    (fun x hx => w.self x _ (by linarith [hx.1])) (fun x hx => law n x (by linarith [hx.1])) (fun x hx => ?_) ?_ s (right_mem_Icc.mpr hs)
  · have d : ∀ j, HasDerivAt (fun s => turn (-phase r (m j) k n s) • P j (ξ n)) ((-(Complex.I * cost r (m j) k x (n + x)) * turn (-phase r (m j) k n x)) • P j (ξ n)) x := fun j => by
      have t : HasDerivAt (fun u : ℝ => turn (-1 * u)) (Complex.I * ((-1 : ℝ) : ℂ) * turn (-1 * phase r (m j) k n x)) (phase r (m j) k n x) := Anyroom.turn_moves (-1) _
      have q := (HasDerivAt.scomp (g₁ := fun u : ℝ => turn (-1 * u)) x t (phase_moves r (m j) k n0 hx.1)).smul_const (P j (ξ n))
      simp only [Function.comp_def, neg_one_mul] at q
      refine q.congr_deriv ?_
      congr 1
      rw [Complex.real_smul]
      push_cast
      ring
    refine (HasDerivAt.fun_sum fun j _ => d j).congr_deriv ?_
    have one : ∀ i, P i (∑ j, turn (-phase r (m j) k n x) • P j (ξ n)) = turn (-phase r (m i) k n x) • P i (ξ n) := fun i => by
      rw [map_sum, Finset.sum_eq_single i (fun j _ ne => by rw [map_smul, apart i j ne.symm, smul_zero]) fun h => absurd (Finset.mem_univ i) h, map_smul, same]
    show _ = -(Complex.I • (∑ j, cost r (m j) k x (n + x) • P j) (∑ j, turn (-phase r (m j) k n x) • P j (ξ n)))
    rw [ContinuousLinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = -(Complex.I • (cost r (m j) k x (n + x) • P j (∑ j, turn (-phase r (m j) k n x) • P j (ξ n))))
    rw [one, ← Complex.coe_smul, smul_smul, smul_smul, ← neg_smul]
    congr 1
    ring
  · show φ 0 (n + 0) = ∑ j, turn (-phase r (m j) k n 0) • P j (ξ n)
    have z : turn 0 = 1 := by simp [turn]
    simp only [phase, intervalIntegral.integral_same, neg_zero, z, one_smul, add_zero, start, all]

#print axioms left_nonneg
#print axioms root_left
#print axioms as_known
#print axioms under_pos
#print axioms under_slope
#print axioms first
#print axioms second
#print axioms energy_pos
#print axioms pace_nonneg
#print axioms gap
#print axioms as_relativity
#print axioms grows
#print axioms between
#print axioms behind
#print axioms left_cont
#print axioms cost_cont
#print axioms phase_moves
#print axioms phase_gap
#print axioms within
#print axioms shows_own_time
end Movinginside
