import Abating
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/- A regular solution of the equation without time and a regular solution of Schrödinger's equation, for waves whose energy has no upper limit and that act on each other directly. If the two agree
   at one volume, they stay together at all later volumes. -/
namespace Together
open Complex Set Fields Steep Abating Falling
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι] {p G : ι → Op E} {U L : Op E} {V : Submodule ℂ (ℝ → E)} {c n q a κ : ℝ} {x y ψ : ℝ → E}

theorem halves (P : Op E) (sP : P.IsSymmetric) (pos : ∀ u, 0 ≤ (⟪u, P u⟫_ℂ).re) (u z : E) : (⟪u + z, P (u + z)⟫_ℂ).re ≤ 2 * ((⟪u, P u⟫_ℂ).re + (⟪z, P z⟫_ℂ).re) := by
  have := pos (u - z)
  have e : (⟪z, P u⟫_ℂ).re = (⟪u, P z⟫_ℂ).re := by rw [re_flip, sP]
  simp only [map_sub, map_add, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, add_re, sub_re, e] at *
  linarith

theorem turned (P : Op E) (u : E) : (⟪I • u, P (I • u)⟫_ℂ).re = (⟪u, P u⟫_ℂ).re := by
  rw [map_smul, inner_smul_left, inner_smul_right, conj_I, ← mul_assoc, neg_mul, I_mul_I]; simp

theorem norm_halves (u z : E) : ‖u + z‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖z‖ ^ 2) := by
  have := parallelogram_law_with_norm ℂ u z
  nlinarith [mul_self_nonneg ‖u - z‖]

/-- The distance to Schrödinger's equation, with a part of the energy added, rises only by the square of the energy. -/
theorem apart_rate (h : Expands V p G U L c n q a) (t : Solves V (Ici a) (fun _ => κ) (K p U n q) x y) (l : Lives V p U κ n q a ψ) {v : ℝ} (hv : v ∈ Ici a) :
    HasDerivWithinAt (fun v => ‖x v + I • y v - ψ v‖ ^ 2 + 1 / 4 * mean p U n q v ((x v + I • y v - ψ v) + (x v - I • y v)))
      (1 / 4 * (⟪(x v + I • y v - ψ v) + (x v - I • y v), K' p U n q v ((x v + I • y v - ψ v) + (x v - I • y v))⟫_ℂ).re + κ / 2 * (⟪K p U n q v (ψ v), K p U n q v (x v)⟫_ℂ).im) (Ici a) v := by
  have mD : (fun v => x v + I • y v - ψ v) ∈ V := V.sub_mem (V.add_mem t.x_in (V.smul_mem I t.y_in)) l.mem
  have mf : (fun v => x v - I • y v) ∈ V := V.sub_mem t.x_in (V.smul_mem I t.y_in)
  have i : (I * I : ℂ) = -1 := I_mul_I
  have dD : ∀ s ∈ Ici a, HasDerivWithinAt (fun v => x v + I • y v - ψ v) (-(I * κ) • ((x s + I • y s - ψ s) + (1 / 2 : ℂ) • K p U n q s ((x s + I • y s - ψ s) + (x s - I • y s)))) (Ici a) s := fun s hs => by
    refine (((t.first s hs).add ((t.second s hs).const_smul I)).sub (l.law s hs)).congr_deriv ?_
    simp only [map_add, map_sub, map_smul]
    match_scalars <;> first | ring1 | linear_combination (-(κ : ℂ)) * i | linear_combination ((κ : ℂ)) * i
  have dS : ∀ s ∈ Ici a, HasDerivWithinAt (fun v => (x v + I • y v - ψ v) + (x v - I • y v)) (-(I * κ) • ((x s + I • y s - ψ s) - (x s - I • y s) - (1 / 2 : ℂ) • K p U n q s (ψ s))) (Ici a) s := fun s hs => by
    refine ((dD s hs).add ((t.first s hs).sub ((t.second s hs).const_smul I))).congr_deriv ?_
    simp only [map_add, map_sub, map_smul]
    match_scalars <;> first | ring1 | linear_combination (-(κ : ℂ)) * i | linear_combination ((κ : ℂ)) * i
  have e : (fun v => ‖x v + I • y v - ψ v‖ ^ 2) = fun v => (⟪x v + I • y v - ψ v, x v + I • y v - ψ v⟫_ℂ).re := by funext v; rw [re_self]
  have d1 := paired (dD v hv) (dD v hv)
  rw [← e] at d1
  refine (d1.add ((h.rate₁ (V.add_mem mD mf) dS hv).const_mul (1 / 4))).congr_deriv ?_
  have hx : (2 : ℂ) • x v = (x v + I • y v - ψ v) + ψ v + (x v - I • y v) := by module
  have hx' : (⟪K p U n q v (ψ v), K p U n q v (x v)⟫_ℂ).im = 1 / 2 * (⟪K p U n q v (ψ v), K p U n q v ((x v + I • y v - ψ v) + ψ v + (x v - I • y v))⟫_ℂ).im := by
    rw [← hx, map_smul, inner_smul_right, mul_im]; simp
  rw [hx']
  simp only [Pi.add_apply]
  set d := x v + I • y v - ψ v
  set f := x v - I • y v
  set P := K p U n q v
  have s : ∀ u z, ⟪P u, z⟫_ℂ = ⟪u, P z⟫_ℂ := h.sym v
  have fl : ∀ u z : E, ⟪z, P u⟫_ℂ = (starRingEnd ℂ) ⟪u, P z⟫_ℂ := fun u z => by rw [← s, inner_conj_symm]
  have r1 : (⟪d, d⟫_ℂ).im = 0 := conj_eq_iff_im.mp (inner_conj_symm _ _)
  have r2 : (⟪d, P d⟫_ℂ).im = 0 := real_of _ (h.sym v) d
  have r3 : (⟪f, P f⟫_ℂ).im = 0 := real_of _ (h.sym v) f
  have r4 : (⟪f, P d⟫_ℂ).im = -(⟪d, P f⟫_ℂ).im := by rw [fl d f, conj_im]
  have r4' : (⟪f, P d⟫_ℂ).re = (⟪d, P f⟫_ℂ).re := by rw [fl d f, conj_re]
  have r5 : (⟪ψ v, P (P (ψ v))⟫_ℂ).im = 0 := by rw [← s]; exact conj_eq_iff_im.mp (inner_conj_symm _ _)
  have r6 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  simp only [map_add, r6, inner_smul_right, inner_smul_left, inner_add_right, inner_add_left, inner_sub_left, neg_mul, neg_re, map_neg, map_mul, conj_I, conj_ofReal, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, add_re, add_im, sub_re, sub_im, r1, r2, r3, r4, r4', r5, s]
  ring

/-- The bounds that a start `x, y` at the volume `a` gives. -/
noncomputable def one (p : ι → Op E) (U : Op E) (c n q a : ℝ) (x y : E) : ℝ := first c (size p U n q a x y) (a ^ q * heat p U n q a x y)
noncomputable def two (p : ι → Op E) (U : Op E) (c n q a : ℝ) (x y : E) : ℝ := second c (size p U n q a x y) (a ^ q * heat p U n q a x y) ((a ^ q) ^ 2 * force p U n q a x y)
/-- The same for the solution of Schrödinger's equation that agrees with it at some later volume. -/
noncomputable def three (p : ι → Op E) (U : Op E) (c n q a : ℝ) (x y : E) : ℝ := second c (2 * size p U n q a x y) (2 * one p U c n q a x y) (2 * two p U c n q a x y)

/-- The number that says how far the two can be from each other at all later volumes, if they agree at the volume `S`. It depends only on the state at the volume `a`. -/
noncomputable def gap (p : ι → Op E) (U : Op E) (c n q κ a : ℝ) (x y : E) (S : ℝ) : ℝ :=
  1 / 2 * one p U c n q a x y * S ^ (-q) + |κ| / 4 * (two p U c n q a x y + three p U c n q a x y) / (2 * q - 1) * S ^ (1 - 2 * q)

variable (h : Expands V p G U L c n q a)
include h

theorem starts : 0 ≤ size p U n q a (x a) (y a) ∧ 0 ≤ a ^ q * heat p U n q a (x a) (y a) ∧ 0 ≤ (a ^ q) ^ 2 * force p U n q a (x a) (y a) := by
  have a0 := h.v0 left_mem_Ici
  have := h.heat_nonneg left_mem_Ici (x a) (y a); have := h.force_nonneg left_mem_Ici (x a) (y a)
  exact ⟨h.size_nonneg left_mem_Ici _ _, by positivity, by positivity⟩

theorem one_nonneg : 0 ≤ one p U c n q a (x a) (y a) := first_nonneg (starts h).1 (starts h).2.1
theorem two_nonneg : 0 ≤ two p U c n q a (x a) (y a) := second_nonneg h.waves.c0 (starts h).1 (starts h).2.1 (starts h).2.2
theorem three_nonneg : 0 ≤ three p U c n q a (x a) (y a) := second_nonneg h.waves.c0 (by linarith [(starts h (x := x) (y := y)).1]) (by linarith [one_nonneg h (x := x) (y := y)]) (by linarith [two_nonneg h (x := x) (y := y)])

omit h in
theorem back {v b s : ℝ} (v0 : 0 < v) (h : (v ^ q) ^ 2 * b ≤ s) : b ≤ s * v ^ (-(2 * q)) := by
  have X0 := Real.rpow_pos_of_pos v0 q
  have e : v ^ (-(2 * q)) = ((v ^ q) ^ 2)⁻¹ := by rw [Real.rpow_neg v0.le, ← Real.rpow_natCast, ← Real.rpow_mul v0.le]; congr 2; push_cast; ring
  rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith

/-- **One time without an energy limit.** The energy of the waves has no upper limit, and the waves act on each other directly. If a regular solution of the equation without time and a regular
    solution of Schrödinger's equation agree at the volume `S`, they stay as close as `gap` at every later volume. -/
theorem stay (t : Solves V (Ici a) (fun _ => κ) (K p U n q) x y) {S : ℝ} (hS : a ≤ S) (l : Lives V p U κ n q S ψ) (agree : ψ S = x S + I • y S) {v : ℝ} (hv : S ≤ v) :
    ‖x v + I • y v - ψ v‖ ^ 2 ≤ gap p U c n q κ a (x a) (y a) S := by
  have hh := h.later hS
  have sub : Ici S ⊆ Ici a := Ici_subset_Ici.mpr hS
  have t' : Solves V (Ici S) (fun _ => κ) (K p U n q) x y := ⟨t.x_in, t.y_in, fun s hs => (t.first s (sub hs)).mono sub, fun s hs => (t.second s (sub hs)).mono sub⟩
  have S0 : 0 < S := hh.v0 left_mem_Ici
  have q0 := h.q0
  have q1 : 0 < 2 * q - 1 := by linarith
  have c0 := h.waves.c0
  obtain ⟨n0, x0, y0⟩ := starts h (x := x) (y := y)
  -- The solution of the equation without time.
  obtain ⟨A', B', P⟩ := h.pushed t
  have one_le : ∀ v ∈ Ici a, v ^ q * heat p U n q v (x v) (y v) ≤ one p U c n q a (x a) (y a) := fun v hv => by have := P.first_le hv; simp only at this; unfold one; linarith
  have two_le : ∀ v ∈ Ici a, (v ^ q) ^ 2 * force p U n q v (x v) (y v) ≤ two p U c n q a (x a) (y a) := fun v hv => P.second_le hv
  have o0 := one_nonneg h (x := x) (y := y)
  have t0 := two_nonneg h (x := x) (y := y)
  have r0 := three_nonneg h (x := x) (y := y)
  -- The solution of Schrödinger's equation at the start.
  have turn : ∀ u z : E, mean p U n q S (u + I • z) ≤ 2 * (mean p U n q S u + mean p U n q S z) := fun u z => by
    have := halves _ (h.sym S) (h.mean_nonneg hS) u (I • z)
    rwa [turned] at this
  have hb1 := one_le S hS
  have hb2 := two_le S hS
  have ax := acted_nonneg (p := p) (U := U) (n := n) (q := q) S (x S)
  have mx := h.mean_nonneg hS (x S)
  have mk := h.mean_nonneg hS (K p U n q S (x S))
  have X0 := Real.rpow_pos_of_pos S0 q
  have N : ‖ψ S‖ ^ 2 ≤ 2 * size p U n q a (x a) (y a) := by
    have k1 := norm_halves (x S) (I • y S)
    have k2 : size p U n q S (x S) (y S) ≤ size p U n q a (x a) (y a) := h.size_falls t left_mem_Ici hS hS
    rw [norm_smul, norm_I, one_mul, ← agree] at k1
    unfold size at k2 ⊢; linarith
  have M : S ^ q * mean p U n q S (ψ S) ≤ 2 * one p U c n q a (x a) (y a) := by
    have k := mul_le_mul_of_nonneg_left (turn (x S) (y S)) X0.le
    rw [← agree] at k
    have := mul_nonneg X0.le ax
    unfold heat at hb1; linarith
  have F : (S ^ q) ^ 2 * acted p U n q S (ψ S) ≤ 2 * two p U c n q a (x a) (y a) := by
    have k1 := norm_halves (K p U n q S (x S)) (I • K p U n q S (y S))
    rw [norm_smul, norm_I, one_mul, ← map_smul, ← map_add, ← agree] at k1
    have k := mul_le_mul_of_nonneg_left k1 (sq_nonneg (S ^ q))
    have := mul_nonneg (sq_nonneg (S ^ q)) mk
    unfold force at hb2; unfold acted at *; linarith
  obtain ⟨-, A₂, B₂, C₂, Q, -⟩ := hh.pushed_lives l N
  have three_le : ∀ v ∈ Ici S, (v ^ q) ^ 2 * acted p U n q v (ψ v) ≤ three p U c n q a (x a) (y a) := fun v hv => (Q.second_le hv).trans (second_mono c0 le_rfl M F)
  -- The distance.
  set C := |κ| / 4 * (two p U c n q a (x a) (y a) + three p U c n q a (x a) (y a)) with hC
  let Φ : ℝ → ℝ := fun v => ‖x v + I • y v - ψ v‖ ^ 2 + 1 / 4 * mean p U n q v ((x v + I • y v - ψ v) + (x v - I • y v))
  have d := fun u (hu : u ∈ Ici S) => (apart_rate hh t' l hu).add (((Sinks.power (p := 1 - 2 * q) (hh.v0 hu)).const_mul (C / (2 * q - 1))).hasDerivWithinAt (s := Ici S))
  have anti : AntitoneOn (fun u => Φ u + C / (2 * q - 1) * u ^ (1 - 2 * q)) (Ici S) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici S) (fun u hu => (d u hu).continuousWithinAt) (fun u hu => (d u (interior_subset hu)).mono interior_subset) fun u hu => ?_
    have hu := interior_subset hu
    have u0 := hh.v0 hu
    have k1 := hh.fall₁ hu ((x u + I • y u - ψ u) + (x u - I • y u))
    have k2 := mul_nonneg (div_nonneg (by linarith) u0.le : 0 ≤ q / u) (hh.mean_nonneg hu ((x u + I • y u - ψ u) + (x u - I • y u)))
    have k3 : acted p U n q u (x u) ≤ two p U c n q a (x a) (y a) * u ^ (-(2 * q)) := back u0 (by
      have := acted_nonneg (p := p) (U := U) (n := n) (q := q) u (y u)
      have := h.mean_nonneg (sub hu) (K p U n q u (x u))
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (two_le u (sub hu))
      unfold force; linarith)
    have k4 : acted p U n q u (ψ u) ≤ three p U c n q a (x a) (y a) * u ^ (-(2 * q)) := back u0 (three_le u hu)
    have k5 : κ / 2 * (⟪K p U n q u (ψ u), K p U n q u (x u)⟫_ℂ).im ≤ C * u ^ (-(2 * q)) := by
      calc _ ≤ |κ / 2 * (⟪K p U n q u (ψ u), K p U n q u (x u)⟫_ℂ).im| := le_abs_self _
        _ = |κ| / 2 * |(⟪K p U n q u (ψ u), K p U n q u (x u)⟫_ℂ).im| := by rw [abs_mul, abs_div]; norm_num
        _ ≤ |κ| / 2 * (‖K p U n q u (ψ u)‖ * ‖K p U n q u (x u)‖) := by gcongr; exact (abs_im_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ |κ| / 2 * ((acted p U n q u (ψ u) + acted p U n q u (x u)) / 2) := by
          gcongr; unfold acted; nlinarith [sq_nonneg (‖K p U n q u (ψ u)‖ - ‖K p U n q u (x u)‖)]
        _ ≤ |κ| / 2 * ((three p U c n q a (x a) (y a) * u ^ (-(2 * q)) + two p U c n q a (x a) (y a) * u ^ (-(2 * q))) / 2) := by gcongr
        _ = _ := by rw [hC]; ring
    have k6 : C / (2 * q - 1) * ((1 - 2 * q) / u * u ^ (1 - 2 * q)) = -(C * u ^ (-(2 * q))) := by
      have : u ^ (1 - 2 * q) = u * u ^ (-(2 * q)) := by rw [sub_eq_add_neg, Real.rpow_add u0, Real.rpow_one]
      have q1' := q1.ne'
      rw [this]; field_simp; ring
    rw [k6]; linarith
  have key := anti (left_mem_Ici) hv hv
  have v0 := hh.v0 hv
  have C0 : 0 ≤ C / (2 * q - 1) := by positivity
  have fin : ‖x v + I • y v - ψ v‖ ^ 2 ≤ Φ v := le_add_of_nonneg_right (mul_nonneg (by norm_num) (hh.mean_nonneg hv _))
  have start : Φ S ≤ 1 / 2 * one p U c n q a (x a) (y a) * S ^ (-q) := by
    have k := turn (x S) (-y S)
    have k0 : mean p U n q S (-y S) = mean p U n q S (y S) := by simp [mean]
    rw [k0, smul_neg, ← sub_eq_add_neg] at k
    have k1 : heat p U n q S (x S) (y S) ≤ one p U c n q a (x a) (y a) * S ^ (-q) := by
      rw [Real.rpow_neg S0.le, ← div_eq_mul_inv, le_div_iff₀ X0]; linarith
    simp only [Φ, agree, sub_self, norm_zero, zero_add]
    unfold heat at k1; linarith
  have last : 0 ≤ C / (2 * q - 1) * v ^ (1 - 2 * q) := by positivity
  have e : gap p U c n q κ a (x a) (y a) S = 1 / 2 * one p U c n q a (x a) (y a) * S ^ (-q) + C / (2 * q - 1) * S ^ (1 - 2 * q) := rfl
  simp only at key
  rw [e]; linarith

omit h in
/-- The bound goes to zero when the volume grows. -/
theorem gap_fades (q0 : 1 / 2 < q) (x y : E) : Filter.Tendsto (gap p U c n q κ a x y) Filter.atTop (nhds 0) := by
  have t1 := (tendsto_rpow_neg_atTop (by linarith : 0 < q)).const_mul (1 / 2 * one p U c n q a x y)
  have t2 := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * q - 1)).const_mul (|κ| / 4 * (two p U c n q a x y + three p U c n q a x y) / (2 * q - 1))
  have := t1.add t2
  simp only [mul_zero, add_zero, neg_sub] at this
  exact this

/-- For every wanted precision there is a volume after which Schrödinger's equation holds at least that well for ever, whichever later volume the two agree at. -/
theorem for_ever (t : Solves V (Ici a) (fun _ => κ) (K p U n q) x y) {ε : ℝ} (ε0 : 0 < ε) : ∃ T, a ≤ T ∧ ∀ S, T ≤ S → ∀ ψ, Lives V p U κ n q S ψ → ψ S = x S + I • y S →
    ∀ v, S ≤ v → ‖x v + I • y v - ψ v‖ ≤ ε := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ((gap_fades (p := p) (U := U) (c := c) (n := n) (a := a) (κ := κ) h.q0 (x a) (y a)).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2)))
  refine ⟨max a T, le_max_left _ _, fun S hS ψ l e v hv => ?_⟩
  have := (stay h t ((le_max_left _ _).trans hS) l e hv).trans (hT S ((le_max_right _ _).trans hS))
  exact (abs_le_of_sq_le_sq' this ε0.le).2

#print axioms apart_rate
#print axioms stay
#print axioms gap_fades
#print axioms for_ever
end Together
