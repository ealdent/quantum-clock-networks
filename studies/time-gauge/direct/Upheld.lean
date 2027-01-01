import Beside
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/- How far a solution of the equation without time can move away from Schrödinger's equation over all later volumes. -/
namespace Upheld
open Complex Set Sinks Beside
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K K' : ℝ → E →L[ℂ] E} {q M m a κ : ℝ} {g f ψ : ℝ → E}

/-- The shrinking part obeys the same equation with the sign of the pace turned round. -/
theorem turned (t : Timeless K κ a g f) : Timeless K (-κ) a f g :=
  ⟨fun v hv => (t.shrink v hv).congr_deriv (by rw [add_comm (f v) (g v)]; push_cast; module), fun v hv => (t.grow v hv).congr_deriv (by rw [add_comm (f v) (g v)]; push_cast; module)⟩

/-- The factor by which a solution can grow. -/
noncomputable def most (M m : ℝ) : ℝ := (1 + M) / (1 - m)

theorem most_ge (h : Holds K K' q M m a) : 1 ≤ most M m := by
  have := h.half; have := h.M0; have := h.m0
  rw [most, le_div_iff₀ (by linarith)]; linarith

/-- What is there at one volume bounds what is there at every later one. -/
theorem bounded (h : Holds K K' q M m a) (t : Timeless K κ a g f) {v w : ℝ} (hv : a ≤ v) (vw : v ≤ w) :
    ‖g w‖ ^ 2 + ‖f w‖ ^ 2 ≤ most M m * (‖g v‖ ^ 2 + ‖f v‖ ^ 2) := by
  have hw := hv.trans vw
  have s := sinks h t (mem_Ici.mpr hv) (mem_Ici.mpr hw) vw
  have p := size_le h hw (g w) (f w)
  have e := heat_le h hv (g v + f v)
  have T : top q M a v ≤ M := by
    have : (a / v) ^ q ≤ 1 := Real.rpow_le_one (div_nonneg h.a0.le (h.a0.le.trans hv)) (div_le_one_of_le₀ hv (h.a0.le.trans hv)) (by linarith [h.q0])
    have := h.M0
    unfold top; nlinarith
  have M0 := h.M0
  have D1 : 0 < 1 - dip q m a w := by linarith [dip_le h hw, h.half]
  have D2 : 1 - m ≤ 1 - dip q m a v := by linarith [dip_le h hv]
  have D3 : 0 < 1 - m := by linarith [h.half]
  have : top q M a v * ‖g v + f v‖ ^ 2 ≤ M * (2 * (‖g v‖ ^ 2 + ‖f v‖ ^ 2)) := by gcongr; exact twice _ _
  simp only at s
  calc ‖g w‖ ^ 2 + ‖f w‖ ^ 2 ≤ (‖g w‖ ^ 2 + ‖f w‖ ^ 2 + 1 / 2 * (⟪g w + f w, K w (g w + f w)⟫_ℂ).re) / (1 - dip q m a w) := by rw [le_div_iff₀ D1]; linarith
    _ ≤ _ := s
    _ ≤ ((1 + M) * (‖g v‖ ^ 2 + ‖f v‖ ^ 2)) / (1 - m) := by gcongr; linarith
    _ = _ := by rw [most]; ring

/-- The number that says how far the growing part can be from Schrödinger's equation, if the two agree at the volume `S`. -/
noncomputable def gap (q M m a κ S : ℝ) : ℝ := (1 / 4 * M + 3 * most M m * m) * a ^ q * S ^ (-q) + |κ| * most M m * ((M * a ^ q) ^ 2 / (2 * q - 1)) * S ^ (1 - 2 * q)

theorem gap_nonneg (h : Holds K K' q M m a) {S : ℝ} (hS : a ≤ S) : 0 ≤ gap q M m a κ S := by
  have := h.a0; have := h.M0; have := h.q0; have := h.m0; have := most_ge h
  have s0 := h.a0.trans_le hS
  have : 0 < 2 * q - 1 := by linarith
  have : 0 ≤ most M m := by linarith
  unfold gap; positivity

/-- **Lasting validity.** If a solution of the equation without time and a solution of Schrödinger's equation agree at the volume `S`, then they stay as close as `gap` at every later volume. -/
theorem stay (h : Holds K K' q M m a) (t : Timeless K κ a g f) (hψ : Lives K κ a ψ) {S v : ℝ} (hS : a ≤ S) (Sv : S ≤ v) (e : ψ S = g S) :
    ‖g v - ψ v‖ ^ 2 ≤ gap q M m a κ S * (‖g S‖ ^ 2 + ‖f S‖ ^ 2) := by
  have S0 := h.a0.trans_le hS
  have v0 := S0.trans_le Sv
  have q1 : 0 < 2 * q - 1 := by linarith [h.q0]
  set N := ‖g S‖ ^ 2 + ‖f S‖ ^ 2 with hN
  have N0 : 0 ≤ N := by positivity
  set B := most M m with hB
  have B1 : 1 ≤ B := most_ge h
  have B0 : 0 ≤ B := by linarith
  set c := |κ| / 4 * (4 * B * N) with hc
  have M0 := h.M0
  have c0 : 0 ≤ c := by positivity
  let Φ : ℝ → ℝ := fun v => ‖g v - ψ v‖ ^ 2 + 1 / 4 * (⟪g v - ψ v + f v, K v (g v - ψ v + f v)⟫_ℂ).re
  let Z : ℝ → ℝ := fun t => -(M * a ^ q) ^ 2 / (2 * q - 1) * t ^ (1 - 2 * q)
  -- Bounds for the sizes.
  have n0 : ∀ u, S ≤ u → ‖g u‖ ^ 2 + ‖f u‖ ^ 2 ≤ B * N := fun u hu => bounded h t hS hu
  have n1 : ∀ u, S ≤ u → ‖ψ u‖ ^ 2 ≤ B * N := fun u hu => by
    rw [steady h hψ (hS.trans hu) hS, e]
    have : 0 ≤ ‖f S‖ ^ 2 := by positivity
    nlinarith
  have n2 : ∀ u, S ≤ u → ‖g u - ψ u + f u‖ ^ 2 ≤ 6 * (B * N) := fun u hu => by
    have a1 := twice (g u + f u) (-ψ u)
    have a2 := twice (g u) (f u)
    rw [show g u + f u + -ψ u = g u - ψ u + f u by abel, norm_neg] at a1
    linarith [n0 u hu, n1 u hu]
  have d : ∀ u ∈ Icc S v, HasDerivAt (fun u => Φ u - c * Z u + 3 / 2 * (B * N) * dip q m a u)
      (1 / 4 * (⟪g u - ψ u + f u, K' u (g u - ψ u + f u)⟫_ℂ).re + κ / 4 * (⟪K u (ψ u), K u (g u + f u)⟫_ℂ).im - c * top q M a u ^ 2 + 3 / 2 * (B * N) * (-(q / u) * dip q m a u)) u := fun u hu =>
    ((apart_rate h t hψ (hS.trans hu.1)).sub ((adds h (hS.trans hu.1)).const_mul c)).add ((dip_rate h (hS.trans hu.1)).const_mul _)
  have anti : AntitoneOn (fun u => Φ u - c * Z u + 3 / 2 * (B * N) * dip q m a u) (Icc S v) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc S v) (fun u hu => (d u hu).continuousAt.continuousWithinAt) (fun u hu => (d u (interior_subset hu)).differentiableAt.differentiableWithinAt) fun u hu => ?_
    have hu := interior_subset hu
    have au := hS.trans hu.1
    rw [(d u hu).deriv]
    have k1 := rises_little h au (g u - ψ u + f u)
    have p : 0 ≤ q / u * dip q m a u := mul_nonneg (div_nonneg (by linarith [h.q0]) (h.a0.le.trans au)) (dip_nonneg h au)
    have k2 := mul_le_mul_of_nonneg_left (n2 u hu.1) p
    have T0 := top_pos h au
    have n3 : ‖ψ u‖ * ‖g u + f u‖ ≤ 4 * B * N := by
      have := twice (g u) (f u)
      nlinarith [sq_nonneg (‖ψ u‖ - ‖g u + f u‖), n0 u hu.1, n1 u hu.1, mul_nonneg B0 N0]
    have k3 : κ / 4 * (⟪K u (ψ u), K u (g u + f u)⟫_ℂ).im ≤ c * top q M a u ^ 2 := by
      calc _ ≤ |κ / 4 * (⟪K u (ψ u), K u (g u + f u)⟫_ℂ).im| := le_abs_self _
        _ = |κ| / 4 * |(⟪K u (ψ u), K u (g u + f u)⟫_ℂ).im| := by rw [abs_mul, abs_div]; norm_num
        _ ≤ |κ| / 4 * (‖K u (ψ u)‖ * ‖K u (g u + f u)‖) := by gcongr; exact (abs_im_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ |κ| / 4 * ((top q M a u * ‖ψ u‖) * (top q M a u * ‖g u + f u‖)) := by gcongr <;> exact act_le h au _
        _ = |κ| / 4 * (‖ψ u‖ * ‖g u + f u‖) * top q M a u ^ 2 := by ring
        _ ≤ _ := by rw [hc]; gcongr
    linarith
  have key := anti (left_mem_Icc.mpr Sv) (right_mem_Icc.mpr Sv) Sv
  have start : Φ S ≤ 1 / 4 * (M * a ^ q) * S ^ (-q) * N := by
    have := heat_le h hS (f S)
    rw [top_eq h hS] at this
    have p : 0 ≤ M * a ^ q * S ^ (-q) := by have := h.a0; positivity
    have : M * a ^ q * S ^ (-q) * ‖f S‖ ^ 2 ≤ M * a ^ q * S ^ (-q) * N := by gcongr; rw [hN]; linarith [sq_nonneg ‖g S‖]
    simp only [Φ, e, sub_self, norm_zero, zero_add]
    norm_num
    linarith
  have fin : ‖g v - ψ v‖ ^ 2 - 3 / 2 * (B * N) * dip q m a v ≤ Φ v := by
    have l : -dip q m a v * ‖g v - ψ v + f v‖ ^ 2 ≤ (⟪g v - ψ v + f v, K v (g v - ψ v + f v)⟫_ℂ).re := h.low v (hS.trans Sv) _
    have := mul_le_mul_of_nonneg_left (n2 v Sv) (dip_nonneg h (hS.trans Sv))
    simp only [Φ]; linarith
  have z : c * Z v - c * Z S ≤ |κ| * B * ((M * a ^ q) ^ 2 / (2 * q - 1)) * S ^ (1 - 2 * q) * N := by
    have : 0 ≤ c * ((M * a ^ q) ^ 2 / (2 * q - 1) * v ^ (1 - 2 * q)) := by have := h.a0; positivity
    have e1 : c * Z v = -(c * ((M * a ^ q) ^ 2 / (2 * q - 1) * v ^ (1 - 2 * q))) := by simp only [Z]; ring
    have e2 : c * Z S = -(|κ| * B * ((M * a ^ q) ^ 2 / (2 * q - 1)) * S ^ (1 - 2 * q) * N) := by simp only [Z, hc]; ring
    rw [e1, e2]; linarith
  have D : dip q m a S = m * a ^ q * S ^ (-q) := dip_eq h hS
  have more : 0 ≤ 3 / 2 * (B * N) * dip q m a S := by have := dip_nonneg h hS; positivity
  have : gap q M m a κ S * N = 1 / 4 * (M * a ^ q) * S ^ (-q) * N + 3 * (B * N) * dip q m a S + |κ| * B * ((M * a ^ q) ^ 2 / (2 * q - 1)) * S ^ (1 - 2 * q) * N := by rw [gap, D, ← hB]; ring
  simp only at key
  linarith

/-- The bound goes to zero when the volume grows. -/
theorem gap_fades (h : Holds K K' q M m a) : Filter.Tendsto (gap q M m a κ) Filter.atTop (nhds 0) := by
  have q0 := h.q0
  have t1 := (tendsto_rpow_neg_atTop (by linarith : 0 < q)).const_mul ((1 / 4 * M + 3 * most M m * m) * a ^ q)
  have t2 := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * q - 1)).const_mul (|κ| * most M m * ((M * a ^ q) ^ 2 / (2 * q - 1)))
  have := t1.add t2
  simp only [mul_zero, add_zero, neg_sub] at this
  exact this

theorem gap_falls (h : Holds K K' q M m a) {S T : ℝ} (hS : a ≤ S) (ST : S ≤ T) : gap q M m a κ T ≤ gap q M m a κ S := by
  have := h.a0; have := h.M0; have q0 := h.q0; have := h.m0; have := most_ge h
  have S0 := h.a0.trans_le hS
  have : 0 < 2 * q - 1 := by linarith
  have : 0 ≤ most M m := by linarith
  have r1 := Real.rpow_le_rpow_of_nonpos S0 ST (by linarith : -q ≤ 0)
  have r2 := Real.rpow_le_rpow_of_nonpos S0 ST (by linarith : 1 - 2 * q ≤ 0)
  unfold gap; gcongr

/-- What two solutions of the equation without time share does not change. -/
theorem shared (h : Holds K K' q M m a) (t : Timeless K κ a g f) {g₂ f₂ : ℝ → E} (t₂ : Timeless K κ a g₂ f₂) {v : ℝ} (hv : a ≤ v) :
    ⟪g v, g₂ v⟫_ℂ - ⟪f v, f₂ v⟫_ℂ = ⟪g a, g₂ a⟫_ℂ - ⟪f a, f₂ a⟫_ℂ := by
  have d : ∀ u, a ≤ u → HasDerivAt (fun u => ⟪g u, g₂ u⟫_ℂ - ⟪f u, f₂ u⟫_ℂ) 0 u := fun u hu => by
    refine ((HasDerivAt.inner ℂ (t.grow u hu) (t₂.grow u hu)).sub (HasDerivAt.inner ℂ (t.shrink u hu) (t₂.shrink u hu))).congr_deriv ?_
    have s := h.sym u hu
    have r6 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, conj_ofReal]
    simp only [map_add, inner_smul_right, inner_smul_left, inner_add_right, inner_add_left, map_neg, map_mul, conj_I, conj_ofReal, s, r6]
    ring
  exact constant_of_has_deriv_right_zero (a := a) (b := v) (fun u hu => (d u hu.1).continuousAt.continuousWithinAt) (fun u hu => (d u hu.1).hasDerivWithinAt) v (right_mem_Icc.mpr hv)

end Upheld

#print axioms Upheld.bounded
#print axioms Upheld.stay
#print axioms Upheld.gap_fades
#print axioms Upheld.shared
