import Burden

/- **Einstein's equations with heavy clocks at rest between the waves.** A clock can rest at a finite distance from the axis only if something holds it. Here a stress in the matter does this. It acts around the axis and along the axis with the same strength, and there is no pressure outwards. The file computes the two parts of Einstein's tensor that were missing. It proves that the equations for this matter are exactly the law for the waves, the speed of light and the rates that the quantum theory uses. The equation for the flow of energy then holds by itself if the axis stays whole. -/
namespace Shells
open Curvature Lapse Burden
open Filter Topology

variable {A P Q R W U : Fin 4 → ℝ → ℝ → ℝ}

/-- The part of Einstein's tensor for the stress around the axis. -/
theorem round (h : Smooth A P Q R W U) (x : Fin 4 → ℝ) (hx : 0 < x 1) : einstein (plain A) 2 2 x =
    Real.exp (2 * A 2 (x 0) (x 1) - 2 * A 1 (x 0) (x 1)) * (U 0 (x 0) (x 1) + U 3 (x 0) (x 1) + Q 0 (x 0) (x 1) ^ 2 + Q 3 (x 0) (x 1) ^ 2 + Q 0 (x 0) (x 1) * Q 3 (x 0) (x 1) - Q 1 (x 0) (x 1) * (Q 0 (x 0) (x 1) + Q 3 (x 0) (x 1)))
      - Real.exp (2 * A 2 (x 0) (x 1) - 2 * A 0 (x 0) (x 1)) * (R 1 (x 0) (x 1) + R 3 (x 0) (x 1) + P 1 (x 0) (x 1) ^ 2 + P 3 (x 0) (x 1) ^ 2 + P 1 (x 0) (x 1) * P 3 (x 0) (x 1) - P 0 (x 0) (x 1) * (P 1 (x 0) (x 1) + P 3 (x 0) (x 1))) := by
  rw [einstein]
  simp only [plain_inv, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [ricci_table h _ _ x hx, plain, Matrix.diagonal_apply_eq, Fin.sum_univ_four, symbol, symbol', Lapse.slope, sign, Real.exp_sub, Real.exp_neg]
  have p := fun i => (Real.exp_pos (2 * A i (x 0) (x 1))).ne'
  have p0 := p 0
  have p1 := p 1
  have p2 := p 2
  have p3 := p 3
  clear p
  generalize Real.exp (2 * A 0 (x 0) (x 1)) = a0 at *
  generalize Real.exp (2 * A 1 (x 0) (x 1)) = a1 at *
  generalize Real.exp (2 * A 2 (x 0) (x 1)) = a2 at *
  generalize Real.exp (2 * A 3 (x 0) (x 1)) = a3 at *
  simp
  field_simp
  ring

/-- The part of Einstein's tensor for the stress along the axis. -/
theorem long (h : Smooth A P Q R W U) (x : Fin 4 → ℝ) (hx : 0 < x 1) : einstein (plain A) 3 3 x =
    Real.exp (2 * A 3 (x 0) (x 1) - 2 * A 1 (x 0) (x 1)) * (U 0 (x 0) (x 1) + U 2 (x 0) (x 1) + Q 0 (x 0) (x 1) ^ 2 + Q 2 (x 0) (x 1) ^ 2 + Q 0 (x 0) (x 1) * Q 2 (x 0) (x 1) - Q 1 (x 0) (x 1) * (Q 0 (x 0) (x 1) + Q 2 (x 0) (x 1)))
      - Real.exp (2 * A 3 (x 0) (x 1) - 2 * A 0 (x 0) (x 1)) * (R 1 (x 0) (x 1) + R 2 (x 0) (x 1) + P 1 (x 0) (x 1) ^ 2 + P 2 (x 0) (x 1) ^ 2 + P 1 (x 0) (x 1) * P 2 (x 0) (x 1) - P 0 (x 0) (x 1) * (P 1 (x 0) (x 1) + P 2 (x 0) (x 1))) := by
  rw [einstein]
  simp only [plain_inv, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [ricci_table h _ _ x hx, plain, Matrix.diagonal_apply_eq, Fin.sum_univ_four, symbol, symbol', Lapse.slope, sign, Real.exp_sub, Real.exp_neg]
  have p := fun i => (Real.exp_pos (2 * A i (x 0) (x 1))).ne'
  have p0 := p 0
  have p1 := p 1
  have p2 := p 2
  have p3 := p 3
  clear p
  generalize Real.exp (2 * A 0 (x 0) (x 1)) = a0 at *
  generalize Real.exp (2 * A 1 (x 0) (x 1)) = a1 at *
  generalize Real.exp (2 * A 2 (x 0) (x 1)) = a2 at *
  generalize Real.exp (2 * A 3 (x 0) (x 1)) = a3 at *
  simp
  field_simp
  ring

/-- The stress in the direction `i` from Einstein's equation, times `8 π G`. -/
noncomputable def stress (A : Fin 4 → ℝ → ℝ → ℝ) (i : Fin 4) (t r : ℝ) : ℝ := einstein (plain A) i i ![t, r, 0, 0] * Real.exp (-(2 * A i t r))

section law
variable (h : Around A P Q R W U) {t r : ℝ} (r0 : 0 < r)
include h r0

/-- **The stress is the same in both directions exactly if the wave obeys its law.** -/
theorem wave : stress A 2 t r - stress A 3 t r = 2 * (Real.exp (-(2 * A 1 t r)) * (U 3 t r + Q 3 t r / r + (Q 0 t r - Q 1 t r) * (Q 3 t r - 1 / (2 * r))) - Real.exp (-(2 * A 0 t r)) * (R 3 t r + (P 1 t r - P 0 t r) * P 3 t r)) := by
  obtain ⟨p, q, k, u⟩ := area_two h r0 (t := t)
  have e2 := round h.toSmooth ![t, r, 0, 0] r0
  have e3 := long h.toSmooth ![t, r, 0, 0] r0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e2 e3
  have p' : P 2 t r = -P 3 t r := by linarith
  have q' : Q 2 t r = r⁻¹ - Q 3 t r := by linarith
  have k' : R 2 t r = -R 3 t r := by linarith
  have u' : U 2 t r = -(r ^ 2)⁻¹ - U 3 t r := by linarith
  rw [stress, stress, e2, e3, p', q', k', u']
  simp only [Real.exp_sub, Real.exp_neg]
  have a0 := (Real.exp_pos (2 * A 0 t r)).ne'
  have a1 := (Real.exp_pos (2 * A 1 t r)).ne'
  have a2 := (Real.exp_pos (2 * A 2 t r)).ne'
  have a3 := (Real.exp_pos (2 * A 3 t r)).ne'
  field_simp
  ring

/-- How fast the speed `P 3 / light` of the wave changes. -/
noncomputable def gain (A P R : Fin 4 → ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := (R 3 t r - P 3 t r * (P 0 t r - P 1 t r)) / light A t r

theorem speed_moves : HasDerivAt (fun t => P 3 t r / light A t r) (gain A P R t r) t := by
  have l : HasDerivAt (fun t => light A t r) (light A t r * (P 0 t r - P 1 t r)) t := ((h.first 0 t r r0).1.fun_sub (h.first 1 t r r0).1).exp
  have l0 : light A t r ≠ 0 := (Real.exp_pos _).ne'
  refine ((h.time 3 t r r0).1.fun_div l l0).congr_deriv ?_
  rw [gain]
  field_simp

omit h r0 in
theorem swing_is (A P Q : Fin 4 → ℝ → ℝ → ℝ) (t r : ℝ) : swing A P Q t r = r * ((P 3 t r / light A t r) ^ 2 + Q 3 t r ^ 2) := by
  rw [swing, light, div_pow, div_eq_mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg, mul_comm (P 3 t r ^ 2)]
  congr 4
  push_cast
  ring

/-- **Einstein's equations give the law of the quantum theory.** Let the matter have no pressure outwards, and the same stress around the axis and along it. Write `ψ = A 3` for the height of the wave, `p` for its speed divided by the speed of light, `G = -(A 0 + A 3)` and `L` for the speed of light. Then the five equations hold that are the definition of a regular solution there. The density `burden` stands for the clocks. -/
theorem obeys (p0 : pressure A t r = 0) (s : stress A 2 t r = stress A 3 t r) :
    HasDerivAt (fun t => A 3 t r) (light A t r * (P 3 t r / light A t r)) t ∧ HasDerivAt (fun t => P 3 t r / light A t r) (gain A P R t r) t ∧
      HasDerivAt (fun r => -(A 0 t r + A 3 t r)) (-(r * ((P 3 t r / light A t r) ^ 2 + Q 3 t r ^ 2))) r ∧
      HasDerivAt (light A t) (-(burden A t r * Real.exp (- -(A 0 t r + A 3 t r) - A 3 t r))) r ∧
      HasDerivAt (fun r => r * light A t r * Q 3 t r) (r * gain A P R t r - burden A t r * Real.exp (- -(A 0 t r + A 3 t r) - A 3 t r) / 2) r := by
  have l0 : light A t r ≠ 0 := (Real.exp_pos _).ne'
  have e : Real.exp (- -(A 0 t r + A 3 t r) - A 3 t r) = rate A t r := by rw [neg_neg, add_sub_cancel_right, rate]
  have f := light_falls h r0 p0
  have l : HasDerivAt (light A t) (light A t r * (Q 0 t r - Q 1 t r)) r := ((h.first 0 t r r0).2.fun_sub (h.first 1 t r r0).2).exp
  have b := f.unique l
  rw [e]
  refine ⟨((h.first 3 t r r0).1).congr_deriv (mul_div_cancel₀ _ l0).symm, speed_moves h r0, ?_, f, ?_⟩
  · rw [← swing_is A P Q t r]
    exact (sweep_grows h r0 p0).fun_neg
  · have w := wave h r0 (t := t)
    rw [s, sub_self] at w
    refine (((hasDerivAt_id r).fun_mul l).fun_mul (h.space 3 t r r0).2).congr_deriv ?_
    have b' : burden A t r * rate A t r = -(light A t r * (Q 0 t r - Q 1 t r)) := by linarith
    rw [b', gain]
    have x : Real.exp (-(2 * A 1 t r)) = light A t r ^ 2 * Real.exp (-(2 * A 0 t r)) := by
      rw [light, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [x] at w
    have y := (Real.exp_pos (-(2 * A 0 t r))).ne'
    have w' : light A t r ^ 2 * (U 3 t r + Q 3 t r / r + (Q 0 t r - Q 1 t r) * (Q 3 t r - 1 / (2 * r))) = R 3 t r + (P 1 t r - P 0 t r) * P 3 t r := by
      have z : Real.exp (-(2 * A 0 t r)) * (light A t r ^ 2 * (U 3 t r + Q 3 t r / r + (Q 0 t r - Q 1 t r) * (Q 3 t r - 1 / (2 * r)))) = Real.exp (-(2 * A 0 t r)) * (R 3 t r + (P 1 t r - P 0 t r) * P 3 t r) := by linarith
      exact mul_left_cancel₀ y z
    have r1 := r0.ne'
    simp only [id]
    field_simp
    field_simp at w'
    linear_combination w'

/-- **The law gives back Einstein's equations.** If the three equations across the space hold with the density `e`, the matter is at rest with this density, it has no pressure outwards, and its stress is the same in both directions. -/
theorem given {e : ℝ} (hG : HasDerivAt (fun r => -(A 0 t r + A 3 t r)) (-(r * ((P 3 t r / light A t r) ^ 2 + Q 3 t r ^ 2))) r) (hL : HasDerivAt (light A t) (-(e * rate A t r)) r)
    (hW : HasDerivAt (fun r => r * light A t r * Q 3 t r) (r * gain A P R t r - e * rate A t r / 2) r) :
    burden A t r = e ∧ pressure A t r = 0 ∧ stress A 2 t r = stress A 3 t r := by
  have l0 : light A t r ≠ 0 := (Real.exp_pos _).ne'
  have r1 := r0.ne'
  have a := hG.unique ((h.first 0 t r r0).2.fun_add (h.first 3 t r r0).2).fun_neg
  rw [← swing_is A P Q t r] at a
  have pr : pressure A t r = 0 := by
    rw [pressure_is h r0]
    obtain ⟨-, q, -, -⟩ := area_two h r0 (t := t)
    have q' : Q 2 t r = r⁻¹ - Q 3 t r := by linarith
    have a' : Q 0 t r = swing A P Q t r - Q 3 t r := by linarith
    rw [a', q', swing, Real.exp_sub, Real.exp_neg, Real.exp_neg]
    have a0 := (Real.exp_pos (2 * A 0 t r)).ne'
    have a1 := (Real.exp_pos (2 * A 1 t r)).ne'
    field_simp
    ring
  have l : HasDerivAt (light A t) (light A t r * (Q 0 t r - Q 1 t r)) r := ((h.first 0 t r r0).2.fun_sub (h.first 1 t r r0).2).exp
  have b := hL.unique l
  have c := (light_falls h r0 pr).unique hL
  have rp : rate A t r ≠ 0 := (Real.exp_pos _).ne'
  refine ⟨mul_right_cancel₀ rp (neg_injective c), pr, ?_⟩
  have w := hW.unique (((hasDerivAt_id r).fun_mul l).fun_mul (h.space 3 t r r0).2)
  simp only [id, gain] at w
  rw [← sub_eq_zero, wave h r0]
  have x : Real.exp (-(2 * A 1 t r)) = light A t r ^ 2 * Real.exp (-(2 * A 0 t r)) := by
    rw [light, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have b' : e * rate A t r = -(light A t r * (Q 0 t r - Q 1 t r)) := by linarith
  rw [b'] at w
  have w' : light A t r ^ 2 * (U 3 t r + Q 3 t r / r + (Q 0 t r - Q 1 t r) * (Q 3 t r - 1 / (2 * r))) = R 3 t r + (P 1 t r - P 0 t r) * P 3 t r := by
    field_simp at w ⊢
    linear_combination -w
  rw [x]
  linear_combination 2 * Real.exp (-(2 * A 0 t r)) * w'
end law

section axis
variable (h : Around A P Q R W U)
include h

/-- Einstein's equation for the flow of energy, for such a metric. -/
theorem flow_is {t r : ℝ} (r0 : 0 < r) : einstein (plain A) 0 1 ![t, r, 0, 0] = (P 1 t r + P 3 t r) / r - 2 * P 3 t r * Q 3 t r := by
  obtain ⟨p, q, -, -⟩ := area_two h r0 (t := t)
  have e := flow h.toSmooth ![t, r, 0, 0] r0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e
  have w : W 2 t r + W 3 t r = 0 := by
    have a := (h.time 2 t r r0).2.fun_add (h.time 3 t r r0).2
    refine a.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds r0] with s s0 using (area_two h s0 (t := t)).1
  have p' : P 2 t r = -P 3 t r := by linarith
  have q' : Q 2 t r = r⁻¹ - Q 3 t r := by linarith
  rw [e, w, p, q, p', q', div_eq_mul_inv]
  ring

/-- **No energy flows.** Let the matter keep its density, have no pressure outwards and the same stress in both directions, at all places inside of `b`. If the axis stays whole, the equation for the flow of energy holds there as well. So it is not a further condition. -/
theorem silent {b : ℝ} {e : ℝ → ℝ} (p0 : ∀ t r, 0 < r → r < b → pressure A t r = 0) (same : ∀ t r, 0 < r → r < b → stress A 2 t r = stress A 3 t r) (keep : ∀ t r, 0 < r → r < b → burden A t r = e r)
    {t : ℝ} (whole : Tendsto (fun r => (P 1 t r + P 3 t r - 2 * r * P 3 t r * Q 3 t r) * light A t r) (𝓝[>] 0) (𝓝 0)) {r : ℝ} (r0 : 0 < r) (rb : r < b) : einstein (plain A) 0 1 ![t, r, 0, 0] = 0 := by
  let H : ℝ → ℝ := fun r => (P 1 t r + P 3 t r - 2 * r * P 3 t r * Q 3 t r) * light A t r
  have ex : ∀ t r, Real.exp (2 * A 1 t r - 2 * A 0 t r) * light A t r ^ 2 = 1 := fun t r => by
    rw [light, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    push_cast
    ring
  have d : ∀ r, 0 < r → r < b → HasDerivAt H 0 r := fun r r0 rb => by
    have l0 : light A t r ≠ 0 := (Real.exp_pos _).ne'
    have r1 := r0.ne'
    have lr : HasDerivAt (light A t) (light A t r * (Q 0 t r - Q 1 t r)) r := ((h.first 0 t r r0).2.fun_sub (h.first 1 t r r0).2).exp
    -- the first equation, and its change in time
    have g : ∀ s, Q 0 s r + Q 3 s r = swing A P Q s r := fun s => ((h.first 0 s r r0).2.fun_add (h.first 3 s r r0).2).unique (sweep_grows h r0 (p0 s r r0 rb))
    have g' : W 0 t r + W 3 t r = r * (Real.exp (2 * A 1 t r - 2 * A 0 t r) * (2 * P 1 t r - 2 * P 0 t r) * P 3 t r ^ 2 + Real.exp (2 * A 1 t r - 2 * A 0 t r) * (2 * P 3 t r * R 3 t r) + 2 * Q 3 t r * W 3 t r) := by
      have a := (h.space 0 t r r0).1.fun_add (h.space 3 t r r0).1
      rw [funext g] at a
      refine a.unique ((((((h.first 1 t r r0).1.const_mul 2).fun_sub ((h.first 0 t r r0).1.const_mul 2)).exp.fun_mul ((h.time 3 t r r0).1.fun_pow 2)).fun_add ((h.space 3 t r r0).1.fun_pow 2)).const_mul r |>.congr_deriv ?_)
      push_cast
      ring
    -- the second equation, and its change in time
    have k : ∀ s, light A s r * (Q 0 s r - Q 1 s r) = -(e r * rate A s r) := fun s => by
      have a : HasDerivAt (light A s) (light A s r * (Q 0 s r - Q 1 s r)) r := ((h.first 0 s r r0).2.fun_sub (h.first 1 s r r0).2).exp
      have b := a.unique (light_falls h r0 (p0 s r r0 rb))
      rwa [keep s r r0 rb] at b
    have k' : W 0 t r - W 1 t r = (Q 0 t r - Q 1 t r) * P 1 t r := by
      have l : HasDerivAt (fun t => light A t r) (light A t r * (P 0 t r - P 1 t r)) t := ((h.first 0 t r r0).1.fun_sub (h.first 1 t r r0).1).exp
      have a := l.fun_mul ((h.space 0 t r r0).1.fun_sub (h.space 1 t r r0).1)
      rw [funext k] at a
      have c : HasDerivAt (fun t => rate A t r) (rate A t r * P 0 t r) t := (h.first 0 t r r0).1.exp
      have b := a.unique (c.const_mul (e r)).fun_neg
      have x : light A t r * (W 0 t r - W 1 t r) = light A t r * ((Q 0 t r - Q 1 t r) * P 1 t r) := by linear_combination b - P 0 t r * k t
      exact mul_left_cancel₀ l0 x
    have w := wave h r0 (t := t)
    rw [same t r r0 rb, sub_self] at w
    have w' : U 3 t r + Q 3 t r / r + (Q 0 t r - Q 1 t r) * (Q 3 t r - 1 / (2 * r)) = Real.exp (2 * A 1 t r - 2 * A 0 t r) * (R 3 t r + (P 1 t r - P 0 t r) * P 3 t r) := by
      have x : Real.exp (-(2 * A 0 t r)) = Real.exp (2 * A 1 t r - 2 * A 0 t r) * Real.exp (-(2 * A 1 t r)) := by rw [← Real.exp_add]; congr 1; ring
      rw [x] at w
      have y := (Real.exp_pos (-(2 * A 1 t r))).ne'
      refine mul_left_cancel₀ y ?_
      linear_combination -w / 2
    refine (((((h.time 1 t r r0).2.fun_add (h.time 3 t r r0).2)).fun_sub ((((hasDerivAt_id r).const_mul 2).fun_mul (h.time 3 t r r0).2).fun_mul (h.space 3 t r r0).2)).fun_mul lr).congr_deriv ?_
    simp only [id]
    have w1 : W 1 t r = W 0 t r - (Q 0 t r - Q 1 t r) * P 1 t r := by linarith
    have w0 : W 0 t r = r * (Real.exp (2 * A 1 t r - 2 * A 0 t r) * (2 * P 1 t r - 2 * P 0 t r) * P 3 t r ^ 2 + Real.exp (2 * A 1 t r - 2 * A 0 t r) * (2 * P 3 t r * R 3 t r) + 2 * Q 3 t r * W 3 t r) - W 3 t r := by linarith
    have u : U 3 t r = Real.exp (2 * A 1 t r - 2 * A 0 t r) * (R 3 t r + (P 1 t r - P 0 t r) * P 3 t r) - Q 3 t r / r - (Q 0 t r - Q 1 t r) * (Q 3 t r - 1 / (2 * r)) := by linarith
    rw [w1, w0, u]
    field_simp
    ring
  have c : ∀ s ∈ Set.Ioo 0 b, H s = H r := fun s hs => by
    refine (convex_Ioo 0 b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := H) (fun x hx => (d x hx.1 hx.2).differentiableAt.differentiableWithinAt) (fun x hx => ?_) hs ⟨r0, rb⟩
    rw [fderivWithin_of_isOpen isOpen_Ioo hx]
    have := (d x hx.1 hx.2).hasFDerivAt.fderiv
    rw [this]
    ext
    simp
  have H0 : H r = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) whole
    filter_upwards [Ioo_mem_nhdsGT (r0.trans rb)] with s hs using (c s hs).symm
  have l0 : light A t r ≠ 0 := (Real.exp_pos _).ne'
  have z := (mul_eq_zero.mp H0).resolve_right l0
  rw [flow_is h r0]
  have r1 := r0.ne'
  field_simp
  linear_combination z
end axis

#print axioms round
#print axioms long
#print axioms wave
#print axioms speed_moves
#print axioms swing_is
#print axioms obeys
#print axioms given
#print axioms flow_is
#print axioms silent
end Shells
