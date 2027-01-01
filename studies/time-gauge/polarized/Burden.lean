import Lapse
import Stilled

/- **What clocks do to the spacetime around an axis.** Clocks with any energies rest around an axis, at any distances, and gravitational waves pass them. Einstein's equations are used with this matter. Two of them give a law for the rates of the clocks alone. A flash of light that goes outwards gets slower at each clock, by the energy of the clock times the rate of the clock, and nowhere else. So the total energy is the sum of what the waves have and of the energies of the clocks, each times its rate. The proper times that all the clocks show then obey one linear equation, whatever the waves do. -/
namespace Burden
open Curvature Lapse
open Filter Topology MeasureTheory

variable {A P Q R W U : Fin 4 → ℝ → ℝ → ℝ}

/-- A smooth metric in which `r` is the distance in this sense: a ring around the axis with the length one along the axis has the area `2 π r`. -/
structure Around (A P Q R W U : Fin 4 → ℝ → ℝ → ℝ) : Prop extends Smooth A P Q R W U where
  area : ∀ t r, 0 < r → A 2 t r + A 3 t r = Real.log r

/-- The rate of a clock at rest: the proper time for each unit of `t`. -/
noncomputable def rate (A : Fin 4 → ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := Real.exp (A 0 t r)

/-- The same rate times the length of a step along the axis. This is the area that such a step sweeps for each unit of `t`. -/
noncomputable def sweep (A : Fin 4 → ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := Real.exp (A 0 t r + A 3 t r)

/-- The speed of light outwards: how much `r` grows on a flash of light for each unit of `t`. -/
noncomputable def light (A : Fin 4 → ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := Real.exp (A 0 t r - A 1 t r)

/-- How much of the full angle is left around the axis at this distance. -/
noncomputable def opening (A : Fin 4 → ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := Real.exp (-(A 1 t r + A 3 t r))

/-- The energy density at rest from Einstein's equation, times `8 π G`. -/
noncomputable def density (A : Fin 4 → ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := einstein (plain A) 0 0 ![t, r, 0, 0] * Real.exp (-(2 * A 0 t r))

/-- The pressure outwards from Einstein's equation, times `8 π G`. -/
noncomputable def pressure (A : Fin 4 → ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := einstein (plain A) 1 1 ![t, r, 0, 0] * Real.exp (-(2 * A 1 t r))

/-- The energy of the clocks for each step of `r` and each unit of length of `z`, times `4 G`. The volume of this piece of space is `2 π r` times the length of the step outwards. -/
noncomputable def burden (A : Fin 4 → ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := r * Real.exp (A 1 t r) * density A t r

/-- The energy of the waves for each step of `r`, times `4 G`. -/
noncomputable def swing (A P Q : Fin 4 → ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := r * (Real.exp (2 * A 1 t r - 2 * A 0 t r) * P 3 t r ^ 2 + Q 3 t r ^ 2)

theorem metric_rate (t r : ℝ) : √(-plain A ![t, r, 0, 0] 0 0) = rate A t r := by
  rw [rate, plain, Matrix.diagonal_apply_eq]
  simp only [sign, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, one_mul, neg_neg]
  rw [two_mul, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]

theorem light_split (t r : ℝ) : light A t r = opening A t r * sweep A t r := by
  rw [light, opening, sweep, ← Real.exp_add]
  congr 1
  ring

theorem swing_pos {t r : ℝ} (r0 : 0 < r) : 0 ≤ swing A P Q t r := by unfold swing; positivity

section law
variable (h : Around A P Q R W U) {t r : ℝ} (r0 : 0 < r)
include h r0

/-- The derivatives of the condition on `r`. -/
theorem area_two : P 2 t r + P 3 t r = 0 ∧ Q 2 t r + Q 3 t r = r⁻¹ ∧ R 2 t r + R 3 t r = 0 ∧ U 2 t r + U 3 t r = -(r ^ 2)⁻¹ := by
  have p : ∀ t, P 2 t r + P 3 t r = 0 := fun t => by
    have a := (h.first 2 t r r0).1.fun_add (h.first 3 t r r0).1
    rw [funext fun s => h.area s r r0] at a
    exact a.unique (hasDerivAt_const _ _)
  have q : ∀ r, 0 < r → Q 2 t r + Q 3 t r = r⁻¹ := fun r r0 => by
    have a := (h.first 2 t r r0).2.fun_add (h.first 3 t r r0).2
    refine a.unique ((Real.hasDerivAt_log r0.ne').congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds r0] with s s0 using h.area t s s0
  refine ⟨p t, q r r0, ?_, ?_⟩
  · have a := (h.time 2 t r r0).1.fun_add (h.time 3 t r r0).1
    rw [funext p] at a
    exact a.unique (hasDerivAt_const _ _)
  · have a := (h.space 2 t r r0).2.fun_add (h.space 3 t r r0).2
    refine a.unique ((hasDerivAt_inv r0.ne').congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds r0] with s s0 using q s s0

/-- The energy density, written out. -/
theorem density_is : density A t r = Real.exp (-(2 * A 1 t r)) * (Q 1 t r / r + Q 2 t r * Q 3 t r) - Real.exp (-(2 * A 0 t r)) * P 3 t r ^ 2 := by
  obtain ⟨p, q, -, u⟩ := area_two h r0 (t := t)
  have e := at_rest h.toSmooth ![t, r, 0, 0] r0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e
  have p' : P 2 t r = -P 3 t r := by linarith
  have q' : Q 2 t r = r⁻¹ - Q 3 t r := by linarith
  have u' : U 2 t r = -(r ^ 2)⁻¹ - U 3 t r := by linarith
  rw [density, e, p', q', u', Real.exp_sub, Real.exp_neg, Real.exp_neg]
  have a := (Real.exp_pos (2 * A 0 t r)).ne'
  have b := (Real.exp_pos (2 * A 1 t r)).ne'
  field_simp
  ring

/-- The pressure outwards, written out. -/
theorem pressure_is : pressure A t r = Real.exp (-(2 * A 1 t r)) * (Q 0 t r / r + Q 2 t r * Q 3 t r) - Real.exp (-(2 * A 0 t r)) * P 3 t r ^ 2 := by
  obtain ⟨p, q, k, -⟩ := area_two h r0 (t := t)
  have e := outwards h.toSmooth ![t, r, 0, 0] r0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e
  have p' : P 2 t r = -P 3 t r := by linarith
  have q' : Q 2 t r = r⁻¹ - Q 3 t r := by linarith
  have k' : R 2 t r = -R 3 t r := by linarith
  rw [pressure, e, p', q', k', Real.exp_sub, Real.exp_neg, Real.exp_neg]
  have a := (Real.exp_pos (2 * A 0 t r)).ne'
  have b := (Real.exp_pos (2 * A 1 t r)).ne'
  field_simp
  ring

/-- **Light gets slower at the clocks, and nowhere else.** The clocks rest and do not press outwards. Then for each step outwards the speed of light falls by the energy of the clocks there times their rate. The waves do not occur in this law. -/
theorem light_falls (p0 : pressure A t r = 0) : HasDerivAt (light A t) (-(burden A t r * rate A t r)) r := by
  have d := ((h.first 0 t r r0).2.fun_sub (h.first 1 t r r0).2).exp
  refine d.congr_deriv ?_
  have a := density_is h r0 (t := t)
  have b := pressure_is h r0 (t := t)
  rw [p0] at b
  have c : Real.exp (-(2 * A 1 t r)) * ((Q 1 t r - Q 0 t r) / r) = density A t r := by rw [a]; linear_combination b
  rw [burden, rate, ← c, Real.exp_sub, show Real.exp (-(2 * A 1 t r)) = (Real.exp (A 1 t r))⁻¹ * (Real.exp (A 1 t r))⁻¹ by rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring]
  have e := (Real.exp_pos (A 1 t r)).ne'
  have r1 := r0.ne'
  field_simp
  ring

/-- **The waves make the rate grow outwards.** For each step outwards the logarithm of the sweep grows by the energy of the waves. The clocks do not occur in this law. -/
theorem sweep_grows (p0 : pressure A t r = 0) : HasDerivAt (fun r => A 0 t r + A 3 t r) (swing A P Q t r) r := by
  refine ((h.first 0 t r r0).2.fun_add (h.first 3 t r r0).2).congr_deriv ?_
  have b := pressure_is h r0 (t := t)
  obtain ⟨-, q, -, -⟩ := area_two h r0 (t := t)
  have q' : Q 2 t r = r⁻¹ - Q 3 t r := by linarith
  rw [p0, q', Real.exp_neg, Real.exp_neg] at b
  rw [swing, Real.exp_sub]
  have a0 := (Real.exp_pos (2 * A 0 t r)).ne'
  have a1 := (Real.exp_pos (2 * A 1 t r)).ne'
  have r1 := r0.ne'
  field_simp at b ⊢
  linarith

/-- **The total energy is conserved.** Where no energy flows outwards and no wave passes, the angle that is left stays the same. -/
theorem opening_keeps (f : einstein (plain A) 0 1 ![t, r, 0, 0] = 0) (calm : P 3 t r * Q 3 t r = 0) : HasDerivAt (fun t => opening A t r) 0 t := by
  obtain ⟨p, q, -, -⟩ := area_two h r0 (t := t)
  have e := flow h.toSmooth ![t, r, 0, 0] r0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e
  have w : W 2 t r + W 3 t r = 0 := by
    have a := (h.time 2 t r r0).2.fun_add (h.time 3 t r r0).2
    refine a.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds r0] with s s0 using (area_two h s0 (t := t)).1
  have p' : P 2 t r = -P 3 t r := by linarith
  have q' : Q 2 t r = r⁻¹ - Q 3 t r := by linarith
  rw [f, p', q', w] at e
  have z : (P 1 t r + P 3 t r) * r⁻¹ = 0 := by linear_combination 2 * calm - e
  have s : P 1 t r + P 3 t r = 0 := (mul_eq_zero.mp z).resolve_right (inv_ne_zero r0.ne')
  refine ((h.first 1 t r r0).1.fun_add (h.first 3 t r r0).1).fun_neg.exp.congr_deriv ?_
  rw [s, neg_zero, mul_zero]
end law

section whole
variable (h : Around A P Q R W U) (p0 : ∀ t r, 0 < r → pressure A t r = 0) {t a b : ℝ}
include h p0

/-- **The law of rates.** From one distance to a larger one the speed of light falls by the energies of all clocks between, each times its rate. -/
theorem rates (a0 : 0 < a) (ab : a ≤ b) (i : IntervalIntegrable (fun r => burden A t r * rate A t r) volume a b) : light A t b = light A t a - ∫ r in a..b, burden A t r * rate A t r := by
  have d : ∀ r ∈ Set.uIcc a b, HasDerivAt (light A t) (-(burden A t r * rate A t r)) r := fun r hr => by
    rw [Set.uIcc_of_le ab] at hr
    exact light_falls h (a0.trans_le hr.1) (p0 t r (a0.trans_le hr.1))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d i.neg
  rw [intervalIntegral.integral_neg] at e
  linarith

/-- The same law from the axis on. There is no clock on the axis itself, so the angle there is the full angle, and the speed of light is the sweep `N` on the axis. -/
theorem rates_axis {N : ℝ} (b0 : 0 < b) (axis : Tendsto (light A t) (𝓝[>] 0) (𝓝 N)) (i : IntervalIntegrable (fun r => burden A t r * rate A t r) volume 0 b) : light A t b = N - ∫ r in (0 : ℝ)..b, burden A t r * rate A t r := by
  have c : Tendsto (light A t) (𝓝[<] b) (𝓝 (light A t b)) := (light_falls h b0 (p0 t b b0)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto b0 (fun r hr => light_falls h hr.1 (p0 t r hr.1)) i.neg axis c
  rw [intervalIntegral.integral_neg] at e
  linarith

/-- The rate on the axis, seen from the distance `b`, is given by the energy of the waves between. -/
theorem sweep_axis {N : ℝ} (b0 : 0 < b) (axis : Tendsto (sweep A t) (𝓝[>] 0) (𝓝 N)) (N0 : 0 < N) (i : IntervalIntegrable (swing A P Q t) volume 0 b) : N = sweep A t b * Real.exp (-∫ r in (0 : ℝ)..b, swing A P Q t r) := by
  have c : Tendsto (fun r => A 0 t r + A 3 t r) (𝓝[<] b) (𝓝 (A 0 t b + A 3 t b)) := (sweep_grows h b0 (p0 t b b0)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have s : Tendsto (fun r => A 0 t r + A 3 t r) (𝓝[>] 0) (𝓝 (Real.log N)) := by
    refine ((Real.continuousAt_log N0.ne').tendsto.comp axis).congr fun r => ?_
    show Real.log (Real.exp _) = _
    rw [Real.log_exp]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto b0 (fun r hr => sweep_grows h hr.1 (p0 t r hr.1)) i s c
  rw [e, sweep, ← Real.exp_add, neg_sub, add_sub_cancel, Real.exp_log N0]

/-- **The total energy.** Let `b` be a place outside, and count the time there, so that the sweep is one at `b`. The space around the axis is whole at the axis. The angle that is left at `b` is what the waves alone would leave, less the energy of each clock times its rate. The total energy for each unit of length, times `4 G`, is one minus this number. So it is linear in the energies of the clocks, for clocks of any weight. -/
theorem total {N : ℝ} (b0 : 0 < b) (outside : sweep A t b = 1) (axis : Tendsto (sweep A t) (𝓝[>] 0) (𝓝 N)) (N0 : 0 < N) (full : Tendsto (opening A t) (𝓝[>] 0) (𝓝 1))
    (i : IntervalIntegrable (fun r => burden A t r * rate A t r) volume 0 b) (j : IntervalIntegrable (swing A P Q t) volume 0 b) :
    opening A t b = Real.exp (-∫ r in (0 : ℝ)..b, swing A P Q t r) - ∫ r in (0 : ℝ)..b, burden A t r * rate A t r := by
  have l : Tendsto (light A t) (𝓝[>] 0) (𝓝 N) := by
    have m := full.mul axis
    rw [one_mul] at m
    exact m.congr fun r => (light_split t r).symm
  have e := rates_axis h p0 b0 l i
  rw [light_split, outside, mul_one] at e
  rw [e]
  have s := sweep_axis h p0 b0 axis N0 j
  rw [outside, one_mul] at s
  rw [← s]

/-- **Clocks have a highest total energy.** The energies of all clocks, each one times its rate, stay below what the waves leave of the full angle. If they came to this limit, no angle would be left. -/
theorem limit {N : ℝ} (b0 : 0 < b) (outside : sweep A t b = 1) (axis : Tendsto (sweep A t) (𝓝[>] 0) (𝓝 N)) (N0 : 0 < N) (full : Tendsto (opening A t) (𝓝[>] 0) (𝓝 1))
    (i : IntervalIntegrable (fun r => burden A t r * rate A t r) volume 0 b) (j : IntervalIntegrable (swing A P Q t) volume 0 b) :
    ∫ r in (0 : ℝ)..b, burden A t r * rate A t r < Real.exp (-∫ r in (0 : ℝ)..b, swing A P Q t r) := by
  have e := total h p0 b0 outside axis N0 full i j
  have o : 0 < opening A t b := Real.exp_pos _
  linarith
end whole

/-- **A law for what the clocks show.** Each clock keeps its energy. The time is counted at a place `b` outside, and the angle that is left there is the same number `u` at all times, because the total energy is conserved. Then for any stretch of time the area `F` that a unit step of the axis sweeps, less the energy of each clock times the proper time that it shows, is `u` times the time outside. This holds whatever the waves do in between. -/
theorem shown (h : Around A P Q R W U) (p0 : ∀ t r, 0 < r → pressure A t r = 0) {b u T : ℝ} (b0 : 0 < b) {N : ℝ → ℝ} (cN : Continuous N) (axis : ∀ t, Tendsto (light A t) (𝓝[>] 0) (𝓝 (N t)))
    {e : ℝ → ℝ} (keep : ∀ t r, 0 < r → burden A t r = e r) (still : ∀ t, light A t b = u) (ce : Continuous e) (cr : Continuous fun p : ℝ × ℝ => rate A p.1 p.2) :
    (∫ t in (0 : ℝ)..T, N t) - ∫ r in (0 : ℝ)..b, e r * ∫ t in (0 : ℝ)..T, rate A t r = u * T := by
  have c : Continuous fun p : ℝ × ℝ => e p.2 * rate A p.1 p.2 := (ce.comp continuous_snd).mul cr
  have at' : ∀ t, u = N t - ∫ r in (0 : ℝ)..b, e r * rate A t r := fun t => by
    have k : ∫ r in (0 : ℝ)..b, burden A t r * rate A t r = ∫ r in (0 : ℝ)..b, e r * rate A t r := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
      rw [Set.uIoc_of_le b0.le] at hr
      show burden A t r * rate A t r = e r * rate A t r
      rw [keep t r hr.1]
    have i : IntervalIntegrable (fun r => burden A t r * rate A t r) volume 0 b := by
      refine ((c.comp (Continuous.prodMk_right t)).intervalIntegrable 0 b).congr ?_
      rw [Set.uIoc_of_le b0.le]
      intro r hr
      show e r * rate A t r = burden A t r * rate A t r
      rw [keep t r hr.1]
    rw [← still t, rates_axis h p0 b0 (axis t) i, k]
  have sum : ∫ t in (0 : ℝ)..T, u = (∫ t in (0 : ℝ)..T, N t) - ∫ t in (0 : ℝ)..T, ∫ r in (0 : ℝ)..b, e r * rate A t r := by
    rw [← intervalIntegral.integral_sub (cN.intervalIntegrable _ _) ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun t r => e r * rate A t r) c 0 b).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t _ => at' t
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at sum
  rw [sum]
  congr 1
  have w := Stilled.swap (V := ℝ) c 0 T 0 b
  rw [w]
  exact intervalIntegral.integral_congr fun r _ => (intervalIntegral.integral_const_mul _ _).symm

#print axioms metric_rate
#print axioms light_split
#print axioms swing_pos
#print axioms area_two
#print axioms density_is
#print axioms pressure_is
#print axioms light_falls
#print axioms sweep_grows
#print axioms opening_keeps
#print axioms rates
#print axioms rates_axis
#print axioms sweep_axis
#print axioms total
#print axioms limit
#print axioms shown
end Burden
