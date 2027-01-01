import Pulses

/- **The rate of clocks in the curved spacetime of the pulse.** The metric of a cylinder wave has, besides the lengths along the axis and around it, the factor `e^γ` in front of `-dτ² + dρ²`. It says how fast clocks run and how long the way outwards is. This file gives `γ` for the pulse as a finite sum. It proves that `γ` vanishes on the axis, that it obeys Einstein's equations `γ_ρ = (ρ/2)(H_τ² + H_ρ²)` and `γ_τ = ρ H_τ H_ρ`, that it is the sum of the squares `m β_m²` which stands in the strong limit theorem, and that far away it is twice the energy of the pulse. -/
namespace Clockrate
open Weber Firm Fleet Least Pulses
open Filter Topology
open scoped ComplexConjugate Real

/-- One source seen from an event: `w` is the complex time, `R` the complex distance, and `x` the place in the unit disc. -/
structure Leg (r w R x : ℂ) : Prop where
  sq : R ^ 2 = w ^ 2 + r ^ 2
  turn : x * (w + R) = -(r * Complex.I)
  sum : w + R ≠ 0
  ne : R ≠ 0
  small : ‖x‖ < 1

/-- What two sources give together. -/
noncomputable def bond (r w R v S : ℂ) : ℂ := -r ^ 2 / (2 * (R * S * (R * S + w * v + r ^ 2)))

theorem leg_source {ζ : ℂ} (hζ : 0 < ζ.re) (ρ τ : ℝ) : Leg ρ (ζ + τ * Complex.I) (root ζ ρ τ) (spot ζ ρ τ) := ⟨root_sq ρ τ, div_mul_cancel₀ _ (sum_ne hζ ρ τ), sum_ne hζ ρ τ, root_ne hζ ρ τ, spot_small hζ ρ τ⟩

/-- The same source, reflected. -/
theorem Leg.mirror {r : ℝ} {w R x : ℂ} (h : Leg r w R x) : Leg r (-conj w) (-conj R) (conj x) where
  sq := by
    have := congrArg conj h.sq
    simp only [map_pow, map_add, Complex.conj_ofReal] at this
    linear_combination this
  turn := by
    have := congrArg conj h.turn
    simp only [map_mul, map_add, map_neg, Complex.conj_ofReal, Complex.conj_I] at this
    linear_combination -this
  sum := fun e => h.sum (by
    have : conj (w + R) = 0 := by rw [map_add]; linear_combination -e
    rwa [map_eq_zero] at this)
  ne := neg_ne_zero.mpr ((map_ne_zero _).mpr h.ne)
  small := by rw [RCLike.norm_conj]; exact h.small

section two
variable {r w R x v S y : ℂ} (h : Leg r w R x) (k : Leg r v S y)
include h

theorem Leg.other : r * x * Complex.I = R - w := by
  refine mul_right_cancel₀ h.sum ?_
  have i := Complex.I_mul_I
  linear_combination r * Complex.I * h.turn - r ^ 2 * i - h.sq

include k

theorem legs_square : (w + R) * (v + S) * (1 - x * y) ^ 2 = 2 * (R * S + w * v + r ^ 2) := by
  have a : x * y * ((w + R) * (v + S)) = -r ^ 2 := by
    have i := Complex.I_mul_I
    linear_combination (y * (v + S)) * h.turn - r * Complex.I * k.turn + r ^ 2 * i
  have b : -(r ^ 2 * (x * y)) = (R - w) * (S - v) := by
    have i := Complex.I_mul_I
    rw [← h.other, ← k.other]
    linear_combination -(r ^ 2 * (x * y)) * i
  linear_combination (x * y - 2) * a + b

theorem legs_apart : 1 - x * y ≠ 0 := fun e => by
  have e' : x * y = 1 := (sub_eq_zero.mp e).symm
  have n := congrArg norm e'
  rw [norm_mul, norm_one] at n
  nlinarith [norm_nonneg x, norm_nonneg y, h.small, k.small]

theorem legs_ne : R * S + w * v + r ^ 2 ≠ 0 := fun e => by
  have := legs_square h k
  rw [e, mul_zero] at this
  exact mul_ne_zero (mul_ne_zero h.sum k.sum) (pow_ne_zero 2 (legs_apart h k)) this

/-- **What two sources give together, as a series.** -/
theorem bond_series : HasSum (fun n : ℕ => ((n : ℂ) + 1) * ((R⁻¹ * x ^ (n + 1)) * (S⁻¹ * y ^ (n + 1)))) (bond r w R v S) := by
  have small : ‖x * y‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg x, norm_nonneg y, h.small, k.small]
  have s := (hasSum_nat_add_iff' 1).mpr (hasSum_coe_mul_geometric_of_norm_lt_one small)
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero] at s
  have t := s.mul_left (R⁻¹ * S⁻¹)
  have a : x * y * ((w + R) * (v + S)) = -r ^ 2 := by
    have i := Complex.I_mul_I
    linear_combination (y * (v + S)) * h.turn - r * Complex.I * k.turn + r ^ 2 * i
  have e : bond r w R v S = R⁻¹ * S⁻¹ * (x * y / (1 - x * y) ^ 2) := by
    have q := legs_square h k
    have n1 := legs_apart h k
    have n2 := legs_ne h k
    have n3 := h.ne
    have n4 := k.ne
    have n5 := h.sum
    have n6 := k.sum
    rw [bond, ← a, show 2 * (R * S * (R * S + w * v + r ^ 2)) = R * S * (2 * (R * S + w * v + r ^ 2)) by ring, ← q]
    field_simp
  rw [e]
  refine t.congr_fun fun n => ?_
  push_cast
  rw [mul_pow]
  ring

/-- `(RS)² = (wv + r²)² + r² (w - v)²`. -/
theorem legs_product : (R * S) ^ 2 = (w * v + r ^ 2) ^ 2 + r ^ 2 * (w - v) ^ 2 := by
  linear_combination S ^ 2 * h.sq + (w ^ 2 + r ^ 2) * k.sq
end two

/-- **The time derivative.** -/
theorem bond_time {R S w v : ℝ → ℂ} {x y r : ℂ} {t : ℝ} (h : Leg r (w t) (R t) x) (k : Leg r (v t) (S t) y) (dw : HasDerivAt w Complex.I t) (dv : HasDerivAt v Complex.I t)
    (dR : HasDerivAt R (w t * Complex.I / R t) t) (dS : HasDerivAt S (v t * Complex.I / S t) t) :
    HasDerivAt (fun t => bond r (w t) (R t) (v t) (S t)) (r / 2 * (-(w t * Complex.I) * (R t)⁻¹ ^ 3 * (-r * (S t)⁻¹ ^ 3) + -r * (R t)⁻¹ ^ 3 * (-(v t * Complex.I) * (S t)⁻¹ ^ 3))) t := by
  have n1 := h.ne
  have n2 := k.ne
  have n3 := legs_ne h k
  have dZ : HasDerivAt (fun t => R t * S t) (Complex.I * (w t + v t) * (w t * v t + r ^ 2) / (R t * S t)) t := by
    refine (dR.fun_mul dS).congr_deriv ?_
    field_simp
    linear_combination w t * k.sq + v t * h.sq
  have dA : HasDerivAt (fun t => R t * S t + w t * v t + r ^ 2) (Complex.I * (w t + v t) * (w t * v t + r ^ 2) / (R t * S t) + (Complex.I * v t + w t * Complex.I)) t := (dZ.fun_add (dw.fun_mul dv)).add_const (r ^ 2)
  have dP := (dZ.fun_mul dA).const_mul 2
  refine ((hasDerivAt_const t (-r ^ 2)).fun_div dP (mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero n1 n2) n3))).congr_deriv ?_
  have goal : ∀ Z a b i : ℂ, Z ≠ 0 → Z + a * b + r ^ 2 ≠ 0 → (0 * (2 * (Z * (Z + a * b + r ^ 2))) - -r ^ 2 * (2 * (i * (a + b) * (a * b + r ^ 2) / Z * (Z + a * b + r ^ 2) + Z * (i * (a + b) * (a * b + r ^ 2) / Z + (i * b + a * i))))) / (2 * (Z * (Z + a * b + r ^ 2))) ^ 2 = r / 2 * (r * i * (a + b) * Z⁻¹ ^ 3) := fun Z a b i z0 z1 => by
    field_simp
    ring
  rw [goal _ _ _ _ (mul_ne_zero n1 n2) n3, mul_inv]
  ring

/-- **The derivative outwards.** -/
theorem bond_space {R S : ℝ → ℂ} {w v x y : ℂ} {r : ℝ} (h : Leg r w (R r) x) (k : Leg r v (S r) y)
    (dR : HasDerivAt R (r / R r) r) (dS : HasDerivAt S (r / S r) r) :
    HasDerivAt (fun r : ℝ => bond r w (R r) v (S r)) (r / 2 * (-(w * Complex.I) * (R r)⁻¹ ^ 3 * (-(v * Complex.I) * (S r)⁻¹ ^ 3) + -r * (R r)⁻¹ ^ 3 * (-r * (S r)⁻¹ ^ 3))) r := by
  have n1 := h.ne
  have n2 := k.ne
  have n3 := legs_ne h k
  have dr : HasDerivAt (fun r : ℝ => (r : ℂ) ^ 2) (2 * r) r := by simpa using ((hasDerivAt_id (r : ℂ)).comp_ofReal).pow 2
  have dZ : HasDerivAt (fun r => R r * S r) (r * (w ^ 2 + v ^ 2 + 2 * r ^ 2) / (R r * S r)) r := by
    refine (dR.fun_mul dS).congr_deriv ?_
    field_simp
    linear_combination (r : ℂ) * k.sq + (r : ℂ) * h.sq
  have dA : HasDerivAt (fun r : ℝ => R r * S r + w * v + (r : ℂ) ^ 2) (r * (w ^ 2 + v ^ 2 + 2 * r ^ 2) / (R r * S r) + 2 * r) r := (dZ.add_const (w * v)).fun_add dr
  have dP := (dZ.fun_mul dA).const_mul 2
  refine ((dr.fun_neg).fun_div dP (mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero n1 n2) n3))).congr_deriv ?_
  have goal : ∀ Z a b r : ℂ, Z ≠ 0 → Z + a * b + r ^ 2 ≠ 0 → Z ^ 2 = (a * b + r ^ 2) ^ 2 + r ^ 2 * (a - b) ^ 2 → (-(2 * r) * (2 * (Z * (Z + a * b + r ^ 2))) - -r ^ 2 * (2 * (r * (a ^ 2 + b ^ 2 + 2 * r ^ 2) / Z * (Z + a * b + r ^ 2) + Z * (r * (a ^ 2 + b ^ 2 + 2 * r ^ 2) / Z + 2 * r)))) / (2 * (Z * (Z + a * b + r ^ 2))) ^ 2 = r / 2 * ((r ^ 2 - a * b) * Z⁻¹ ^ 3) := fun Z a b r z0 z1 q => by
    field_simp
    linear_combination -(r * (2 * Z + a * b + r ^ 2)) * q
  rw [goal _ _ _ _ (mul_ne_zero n1 n2) n3 (legs_product h k), mul_inv]
  linear_combination (-(r / 2 * (w * v * (R r)⁻¹ ^ 3 * (S r)⁻¹ ^ 3) : ℂ)) * Complex.I_mul_I

/-- **Far away.** Only a source and a reflected one leave something. -/
theorem bond_far {w v : ℂ} {R S : ℝ → ℂ} {x y : ℝ → ℂ} (h : ∀ r : ℝ, Leg r w (R r) (x r)) (k : ∀ r : ℝ, Leg r v (S r) (y r)) (ne : w - v ≠ 0) {s : ℂ} (hs : s ^ 2 = 1) (t : Tendsto (fun r : ℝ => R r * S r / (r : ℂ) ^ 2) atTop (𝓝 s)) :
    Tendsto (fun r : ℝ => bond r w (R r) v (S r)) atTop (𝓝 ((s - 1) / (2 * (w - v) ^ 2))) := by
  have s0 : s ≠ 0 := fun e => by simp [e] at hs
  have z : Tendsto (fun r : ℝ => ((r : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (𝓝 0) := (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
    exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp this
  have l : Tendsto (fun r : ℝ => (R r * S r / (r : ℂ) ^ 2)⁻¹ * (w * v * ((r : ℂ) ^ 2)⁻¹ + 1)) atTop (𝓝 (s⁻¹ * (w * v * 0 + 1))) := (t.inv₀ s0).mul ((z.const_mul _).add_const 1)
  have l' := (l.const_sub 1).const_mul (-(2 * (w - v) ^ 2)⁻¹)
  have e : -(2 * (w - v) ^ 2)⁻¹ * (1 - s⁻¹ * (w * v * 0 + 1)) = (s - 1) / (2 * (w - v) ^ 2) := by
    have i : s⁻¹ = s := inv_eq_of_mul_eq_one_left (by rw [← pow_two, hs])
    rw [i]
    field_simp
    ring
  rw [e] at l'
  refine l'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r r0
  have r1 : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have n1 := (h r).ne
  have n2 := (k r).ne
  have n3 := legs_ne (h r) (k r)
  have q := legs_product (h r) (k r)
  rw [bond]
  field_simp
  linear_combination -q

/-- Two sources on the same side leave nothing. -/
theorem bond_gone {w v : ℂ} {R S : ℝ → ℂ} {s : ℂ} (hs : s * (s + 1) ≠ 0) (t : Tendsto (fun r : ℝ => R r * S r / (r : ℂ) ^ 2) atTop (𝓝 s)) :
    Tendsto (fun r : ℝ => bond r w (R r) v (S r)) atTop (𝓝 0) := by
  have z : Tendsto (fun r : ℝ => ((r : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (𝓝 0) := (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
    exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp this
  have l := z.neg.div ((t.mul (t.add ((z.const_mul (w * v)).add_const 1))).const_mul 2) (by simpa using hs)
  rw [neg_zero, zero_div] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r r0
  have r1 : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have e : 2 * (R r * S r / (r : ℂ) ^ 2 * (R r * S r / (r : ℂ) ^ 2 + (w * v * ((r : ℂ) ^ 2)⁻¹ + 1))) = 2 * (R r * S r * (R r * S r + w * v + r ^ 2)) * (((r : ℂ) ^ 2)⁻¹ * ((r : ℂ) ^ 2)⁻¹) := by
    field_simp
    ring
  show -((r : ℂ) ^ 2)⁻¹ / (2 * (R r * S r / (r : ℂ) ^ 2 * (R r * S r / (r : ℂ) ^ 2 + (w * v * ((r : ℂ) ^ 2)⁻¹ + 1)))) = bond r w (R r) v (S r)
  rw [e, bond, show -((r : ℂ) ^ 2)⁻¹ = -(r : ℂ) ^ 2 * (((r : ℂ) ^ 2)⁻¹ * ((r : ℂ) ^ 2)⁻¹) by field_simp]
  exact mul_div_mul_right _ _ (mul_ne_zero (inv_ne_zero (pow_ne_zero 2 r1)) (inv_ne_zero (pow_ne_zero 2 r1)))

/-- The complex distance grows like the distance. -/
theorem root_far {ζ : ℂ} (hζ : 0 < ζ.re) (τ : ℝ) : Tendsto (fun r : ℝ => root ζ r τ / r) atTop (𝓝 1) := by
  have z : Tendsto (fun r : ℝ => ((r : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
  have b := z.const_mul (‖ζ + τ * Complex.I‖ ^ 2)
  rw [mul_zero] at b
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ b
  filter_upwards [eventually_gt_atTop 0] with r r0
  have r1 : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have p : (root ζ r τ / r - 1) * (root ζ r τ / r + 1) = (ζ + τ * Complex.I) ^ 2 * (((r ^ 2)⁻¹ : ℝ) : ℂ) := by
    have := root_sq (ζ := ζ) r τ
    push_cast
    field_simp
    linear_combination this
  have one : 1 ≤ ‖root ζ r τ / r + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.one_re, Complex.div_ofReal_re]
    have := div_pos (root_re hζ r τ) r0
    linarith
  have n := congrArg norm p
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at n
  rw [← n]
  exact le_mul_of_one_le_right (norm_nonneg _) one

/-- **The logarithm `γ` of the factor in front of `-dτ² + dρ²`.** -/
noncomputable def gamma (L : List (ℂ × ℝ)) (ρ τ : ℝ) : ℝ := (L.map fun p => (L.map fun q => 2 * p.2 * q.2 *
  (bond ρ (p.1 + τ * Complex.I) (root p.1 ρ τ) (q.1 + τ * Complex.I) (root q.1 ρ τ) - bond ρ (p.1 + τ * Complex.I) (root p.1 ρ τ) (-conj (q.1 + τ * Complex.I)) (-conj (root q.1 ρ τ))).re).sum).sum

/-- The time derivative of the height, and the derivative outwards. -/
noncomputable def heightT (L : List (ℂ × ℝ)) (ρ τ : ℝ) : ℝ := (L.map fun p => 2 * p.2 * (-((p.1 + τ * Complex.I) * Complex.I) * (root p.1 ρ τ)⁻¹ ^ 3).re).sum
noncomputable def heightR (L : List (ℂ × ℝ)) (ρ τ : ℝ) : ℝ := (L.map fun p => 2 * p.2 * (-(ρ : ℂ) * (root p.1 ρ τ)⁻¹ ^ 3).re).sum

/-- **On the axis `γ` vanishes.** -/
theorem gamma_axis (L : List (ℂ × ℝ)) (τ : ℝ) : gamma L 0 τ = 0 := by
  have b : ∀ w R v S : ℂ, bond ((0 : ℝ) : ℂ) w R v S = 0 := fun w R v S => by simp [bond]
  simp only [gamma, b, sub_zero, Complex.zero_re, mul_zero]
  simp

theorem list_derives {L : List (ℂ × ℝ)} {f : ℂ × ℝ → ℝ → ℝ} {f' : ℂ × ℝ → ℝ} {t : ℝ} (h : ∀ p ∈ L, HasDerivAt (f p) (f' p) t) : HasDerivAt (fun t => (L.map fun p => f p t).sum) (L.map f').sum t := by
  induction L with
  | nil => simpa using hasDerivAt_const t (0 : ℝ)
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h p List.mem_cons_self).fun_add (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem list_product {α : Type*} (L M : List α) (f g : α → ℝ) : (L.map fun p => (M.map fun q => f p * g q).sum).sum = (L.map f).sum * (M.map g).sum := by
  rw [← List.sum_map_mul_right]
  exact congrArg List.sum (List.map_congr_left fun p _ => List.sum_map_mul_left _ _ _)

theorem list_two (L : List (ℂ × ℝ)) (e : ℝ) (a b c d : ℂ × ℝ → ℝ) : (L.map fun p => (L.map fun q => e * (a p * b q + c p * d q)).sum).sum = e * ((L.map a).sum * (L.map b).sum + (L.map c).sum * (L.map d).sum) := by
  rw [← list_product, ← list_product, ← List.sum_map_add, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  rw [← List.sum_map_add, ← List.sum_map_mul_left]

/-- A product and the product with the reflected factor. -/
theorem real_two (r : ℝ) (A B C D : ℂ) : (r / 2 * (A * D + B * C) - r / 2 * (A * -conj D + B * -conj C)).re = r * (A.re * D.re + B.re * C.re) := by
  have e : (r / 2 * (A * D + B * C) - r / 2 * (A * -conj D + B * -conj C)) = r * (A * (((D + conj D) / 2)) + B * ((C + conj C) / 2)) := by ring
  have h : ∀ z : ℂ, (z + conj z) / 2 = (z.re : ℂ) := fun z => by rw [Complex.add_conj]; push_cast; ring
  rw [e, h, h, Complex.re_ofReal_mul, Complex.add_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal]

theorem conj_derives {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) : HasDerivAt (fun x => -conj (f x)) (-conj f') x := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h).fun_neg

theorem list_limits {α : Type*} {l : Filter α} {M : List (ℂ × ℝ)} {f : ℂ × ℝ → α → ℝ} {a : ℂ × ℝ → ℝ} (h : ∀ p ∈ M, Tendsto (f p) l (𝓝 (a p))) : Tendsto (fun x => (M.map fun p => f p x).sum) l (𝓝 (M.map a).sum) := by
  induction M with
  | nil => simpa using tendsto_const_nhds
  | cons p M ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h p List.mem_cons_self).add (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- The coefficients of the logarithm of the metric around an event: on the axis it is `H + ∑ 2 β_m cos (m θ)` at the instant `τ + ρ cos θ`. The entry `k` belongs to `m = k + 1`. -/
noncomputable def coef (L : List (ℂ × ℝ)) (ρ τ : ℝ) (k : ℕ) : ℝ := (L.map fun p => 2 * p.2 * ((root p.1 ρ τ)⁻¹ * spot p.1 ρ τ ^ (k + 1)).re).sum

theorem list_series {M : List (ℂ × ℝ)} {f : ℂ × ℝ → ℕ → ℝ} {a : ℂ × ℝ → ℝ} (h : ∀ p ∈ M, HasSum (f p) (a p)) : HasSum (fun n => (M.map fun p => f p n).sum) (M.map a).sum := by
  induction M with
  | nil => simpa using hasSum_zero
  | cons p M ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h p List.mem_cons_self).add (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

section wave
variable {L : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re) (ρ τ : ℝ)
include hL

theorem height_time : HasDerivAt (fun τ => height L ρ τ) (heightT L ρ τ) τ := by
  refine list_derives fun p hp => ?_
  have t := real_part (inv_time (hL p hp) ρ τ 1)
  simp only [pow_one, Nat.cast_one, neg_mul, one_mul] at t
  simp only [neg_mul]
  exact t.const_mul _

theorem height_space : HasDerivAt (fun ρ => height L ρ τ) (heightR L ρ τ) ρ := by
  refine list_derives fun p hp => ?_
  have t := real_part (inv_space (hL p hp) ρ τ 1)
  simp only [pow_one, Nat.cast_one, neg_mul, one_mul] at t
  simp only [neg_mul]
  exact t.const_mul _

/-- **Einstein's equation for `γ` in time**: `γ_τ = ρ H_τ H_ρ`. -/
theorem gamma_time : HasDerivAt (fun τ => gamma L ρ τ) (ρ * (heightT L ρ τ * heightR L ρ τ)) τ := by
  let T : ℂ × ℝ → ℂ := fun p => -((p.1 + τ * Complex.I) * Complex.I) * (root p.1 ρ τ)⁻¹ ^ 3
  let U : ℂ × ℝ → ℂ := fun p => -(ρ : ℂ) * (root p.1 ρ τ)⁻¹ ^ 3
  have d : ∀ p ∈ L, ∀ q ∈ L, HasDerivAt (fun τ : ℝ => 2 * p.2 * q.2 * (bond ρ (p.1 + τ * Complex.I) (root p.1 ρ τ) (q.1 + τ * Complex.I) (root q.1 ρ τ) - bond ρ (p.1 + τ * Complex.I) (root p.1 ρ τ) (-conj (q.1 + τ * Complex.I)) (-conj (root q.1 ρ τ))).re)
      (ρ / 2 * (2 * p.2 * (T p).re * (2 * q.2 * (U q).re) + 2 * p.2 * (U p).re * (2 * q.2 * (T q).re))) τ := fun p hp q hq => by
    have line : ∀ ζ : ℂ, HasDerivAt (fun τ : ℝ => ζ + (τ : ℂ) * Complex.I) Complex.I τ := fun ζ => by simpa using ((hasDerivAt_id (τ : ℂ)).comp_ofReal.mul_const Complex.I).const_add ζ
    have lp := leg_source (hL p hp) ρ τ
    have lq := leg_source (hL q hq) ρ τ
    have rp := root_time (hL p hp) ρ τ
    have rq := root_time (hL q hq) ρ τ
    have one := bond_time lp lq (line p.1) (line q.1) rp rq
    have dv : HasDerivAt (fun τ : ℝ => -conj (q.1 + (τ : ℂ) * Complex.I)) Complex.I τ := by simpa using conj_derives (line q.1)
    have dS : HasDerivAt (fun τ : ℝ => -conj (root q.1 ρ τ)) (-conj (q.1 + τ * Complex.I) * Complex.I / -conj (root q.1 ρ τ)) τ := by
      refine (conj_derives rq).congr_deriv ?_
      rw [map_div₀, map_mul, Complex.conj_I, neg_mul, neg_div_neg_eq, mul_neg, neg_div, neg_neg]
    have two := bond_time lp lq.mirror (line p.1) dv rp dS
    refine ((real_part (one.fun_sub two)).const_mul (2 * p.2 * q.2)).congr_deriv ?_
    have c1 : -(-conj (q.1 + τ * Complex.I) * Complex.I) * (-conj (root q.1 ρ τ))⁻¹ ^ 3 = -conj (T q) := by
      simp only [T, map_mul, map_neg, map_pow, map_inv₀, Complex.conj_I]
      rw [inv_neg]
      ring
    have c2 : -(ρ : ℂ) * (-conj (root q.1 ρ τ))⁻¹ ^ 3 = -conj (U q) := by
      simp only [U, map_mul, map_neg, map_pow, map_inv₀, Complex.conj_ofReal]
      rw [inv_neg]
      ring
    rw [c1, c2]
    have r := real_two ρ (T p) (U p) (T q) (U q)
    calc _ = 2 * p.2 * q.2 * (ρ * ((T p).re * (U q).re + (U p).re * (T q).re)) := congrArg _ r
      _ = _ := by ring
  refine (list_derives fun p hp => list_derives fun q hq => d p hp q hq).congr_deriv ?_
  rw [list_two L (ρ / 2) (fun p => 2 * p.2 * (T p).re) (fun p => 2 * p.2 * (U p).re) (fun p => 2 * p.2 * (U p).re) (fun p => 2 * p.2 * (T p).re)]
  show ρ / 2 * (heightT L ρ τ * heightR L ρ τ + heightR L ρ τ * heightT L ρ τ) = _
  ring

/-- **Einstein's equation for `γ` outwards**: `γ_ρ = (ρ/2)(H_τ² + H_ρ²)`. -/
theorem gamma_space : HasDerivAt (fun ρ => gamma L ρ τ) (ρ / 2 * (heightT L ρ τ ^ 2 + heightR L ρ τ ^ 2)) ρ := by
  let T : ℂ × ℝ → ℂ := fun p => -((p.1 + τ * Complex.I) * Complex.I) * (root p.1 ρ τ)⁻¹ ^ 3
  let U : ℂ × ℝ → ℂ := fun p => -(ρ : ℂ) * (root p.1 ρ τ)⁻¹ ^ 3
  have d : ∀ p ∈ L, ∀ q ∈ L, HasDerivAt (fun ρ : ℝ => 2 * p.2 * q.2 * (bond ρ (p.1 + τ * Complex.I) (root p.1 ρ τ) (q.1 + τ * Complex.I) (root q.1 ρ τ) - bond ρ (p.1 + τ * Complex.I) (root p.1 ρ τ) (-conj (q.1 + τ * Complex.I)) (-conj (root q.1 ρ τ))).re)
      (ρ / 2 * (2 * p.2 * (T p).re * (2 * q.2 * (T q).re) + 2 * p.2 * (U p).re * (2 * q.2 * (U q).re))) ρ := fun p hp q hq => by
    have lp := leg_source (hL p hp) ρ τ
    have lq := leg_source (hL q hq) ρ τ
    have rp := root_space (hL p hp) ρ τ
    have rq := root_space (hL q hq) ρ τ
    have one := bond_space lp lq rp rq
    have dS : HasDerivAt (fun ρ : ℝ => -conj (root q.1 ρ τ)) (ρ / -conj (root q.1 ρ τ)) ρ := by
      refine (conj_derives rq).congr_deriv ?_
      rw [map_div₀, Complex.conj_ofReal, div_neg]
    have two := bond_space lp lq.mirror rp dS
    refine ((real_part (one.fun_sub two)).const_mul (2 * p.2 * q.2)).congr_deriv ?_
    have c1 : -(-conj (q.1 + τ * Complex.I) * Complex.I) * (-conj (root q.1 ρ τ))⁻¹ ^ 3 = -conj (T q) := by
      simp only [T, map_mul, map_neg, map_pow, map_inv₀, Complex.conj_I]
      rw [inv_neg]
      ring
    have c2 : -(ρ : ℂ) * (-conj (root q.1 ρ τ))⁻¹ ^ 3 = -conj (U q) := by
      simp only [U, map_mul, map_neg, map_pow, map_inv₀, Complex.conj_ofReal]
      rw [inv_neg]
      ring
    rw [c1, c2]
    have r := real_two ρ (T p) (U p) (U q) (T q)
    calc _ = 2 * p.2 * q.2 * (ρ * ((T p).re * (T q).re + (U p).re * (U q).re)) := congrArg _ r
      _ = _ := by ring
  refine (list_derives fun p hp => list_derives fun q hq => d p hp q hq).congr_deriv ?_
  rw [list_two L (ρ / 2) (fun p => 2 * p.2 * (T p).re) (fun p => 2 * p.2 * (T p).re) (fun p => 2 * p.2 * (U p).re) (fun p => 2 * p.2 * (U p).re)]
  show ρ / 2 * (heightT L ρ τ * heightT L ρ τ + heightR L ρ τ * heightR L ρ τ) = _
  ring

/-- **Far away `γ` is twice the energy of the pulse.** -/
theorem gamma_far : Tendsto (fun ρ => gamma L ρ τ) atTop (𝓝 (2 * energy L)) := by
  have d : ∀ p ∈ L, ∀ q ∈ L, Tendsto (fun ρ : ℝ => 2 * p.2 * q.2 * (bond ρ (p.1 + τ * Complex.I) (root p.1 ρ τ) (q.1 + τ * Complex.I) (root q.1 ρ τ) - bond ρ (p.1 + τ * Complex.I) (root p.1 ρ τ) (-conj (q.1 + τ * Complex.I)) (-conj (root q.1 ρ τ))).re) atTop
      (𝓝 (2 * (p.2 * q.2 * ((p.1 + conj q.1) ^ 2)⁻¹.re))) := fun p hp q hq => by
    have fp := root_far (hL p hp) τ
    have fq := root_far (hL q hq) τ
    have near : Tendsto (fun r : ℝ => root p.1 r τ * root q.1 r τ / (r : ℂ) ^ 2) atTop (𝓝 1) := by
      have m := fp.mul fq
      rw [one_mul] at m
      exact m.congr fun r => by rw [div_mul_div_comm, pow_two]
    have back : Tendsto (fun r : ℝ => root p.1 r τ * -conj (root q.1 r τ) / (r : ℂ) ^ 2) atTop (𝓝 (-1)) := by
      have c := ((Complex.continuous_conj.tendsto _).comp fq).neg
      have m := fp.mul c
      rw [map_one, one_mul] at m
      refine m.congr fun r => ?_
      simp only [Function.comp_apply, map_div₀, Complex.conj_ofReal]
      ring
    have w : p.1 + τ * Complex.I - -conj (q.1 + τ * Complex.I) = p.1 + conj q.1 := by
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have ne : p.1 + τ * Complex.I - -conj (q.1 + τ * Complex.I) ≠ 0 := fun e => by
      rw [w] at e
      have := congrArg Complex.re e
      rw [Complex.add_re, Complex.conj_re, Complex.zero_re] at this
      linarith [hL p hp, hL q hq]
    have one := bond_gone (w := p.1 + τ * Complex.I) (v := q.1 + τ * Complex.I) (by norm_num) near
    have two := bond_far (fun r => leg_source (hL p hp) r τ) (fun r => (leg_source (hL q hq) r τ).mirror) ne (by norm_num) back
    rw [w] at two
    have l := ((Complex.continuous_re.tendsto _).comp (one.sub two)).const_mul (2 * p.2 * q.2)
    have e : 2 * p.2 * q.2 * (0 - (-1 - 1) / (2 * (p.1 + conj q.1) ^ 2)).re = 2 * (p.2 * q.2 * ((p.1 + conj q.1) ^ 2)⁻¹.re) := by
      rw [show (0 - (-1 - 1) / (2 * (p.1 + conj q.1) ^ 2)) = ((p.1 + conj q.1) ^ 2)⁻¹ by field_simp; ring]
      ring
    rw [e] at l
    exact l
  have t := list_limits (M := L) fun p hp => list_limits (M := L) fun q hq => d p hp q hq
  simp only [List.sum_map_mul_left] at t
  exact t

/-- **`γ` is the sum of the `m β_m²`.** -/
theorem gamma_series : HasSum (fun k : ℕ => ((k : ℝ) + 1) * coef L ρ τ k ^ 2) (gamma L ρ τ) := by
  let A : ℂ × ℝ → ℕ → ℂ := fun p k => (root p.1 ρ τ)⁻¹ * spot p.1 ρ τ ^ (k + 1)
  have d : ∀ p ∈ L, ∀ q ∈ L, HasSum (fun k : ℕ => ((k : ℝ) + 1) * (2 * p.2 * (A p k).re * (2 * q.2 * (A q k).re))) (2 * p.2 * q.2 * (bond ρ (p.1 + τ * Complex.I) (root p.1 ρ τ) (q.1 + τ * Complex.I) (root q.1 ρ τ) - bond ρ (p.1 + τ * Complex.I) (root p.1 ρ τ) (-conj (q.1 + τ * Complex.I)) (-conj (root q.1 ρ τ))).re) := fun p hp q hq => by
    have lp := leg_source (hL p hp) ρ τ
    have lq := leg_source (hL q hq) ρ τ
    have s := (Complex.hasSum_re ((bond_series lp lq).sub (bond_series lp lq.mirror))).mul_left (2 * p.2 * q.2)
    refine s.congr_fun fun k => ?_
    have e : ((k : ℂ) + 1) * ((root p.1 ρ τ)⁻¹ * spot p.1 ρ τ ^ (k + 1) * ((root q.1 ρ τ)⁻¹ * spot q.1 ρ τ ^ (k + 1))) - ((k : ℂ) + 1) * ((root p.1 ρ τ)⁻¹ * spot p.1 ρ τ ^ (k + 1) * ((-conj (root q.1 ρ τ))⁻¹ * conj (spot q.1 ρ τ) ^ (k + 1))) = (((k : ℝ) + 1 : ℝ) : ℂ) * (A p k * (((2 * (A q k).re : ℝ)) : ℂ)) := by
      have c : (((2 * (A q k).re : ℝ)) : ℂ) = A q k + conj (A q k) := (Complex.add_conj _).symm
      rw [c]
      simp only [A, map_mul, map_pow, map_inv₀]
      rw [inv_neg]
      push_cast
      ring
    rw [e, Complex.re_ofReal_mul, Complex.re_mul_ofReal]
    ring
  refine (list_series fun p hp => list_series fun q hq => d p hp q hq).congr_fun fun k => ?_
  simp only [List.sum_map_mul_left]
  rw [List.sum_map_mul_right, pow_two]
  rfl

theorem gamma_nonneg : 0 ≤ gamma L ρ τ := (gamma_series hL ρ τ).nonneg fun k => by positivity
end wave

#print axioms leg_source
#print axioms Leg.mirror
#print axioms Leg.other
#print axioms legs_square
#print axioms legs_apart
#print axioms legs_ne
#print axioms bond_series
#print axioms legs_product
#print axioms bond_time
#print axioms bond_space
#print axioms bond_far
#print axioms bond_gone
#print axioms root_far
#print axioms gamma_axis
#print axioms list_derives
#print axioms list_product
#print axioms list_two
#print axioms real_two
#print axioms conj_derives
#print axioms list_limits
#print axioms list_series
#print axioms height_time
#print axioms height_space
#print axioms gamma_time
#print axioms gamma_space
#print axioms gamma_far
#print axioms gamma_series
#print axioms gamma_nonneg
end Clockrate
