import Sinks

/- Two numbers that fall when the volume grows. Each one gets small pushes from the other, but the pushes add up to something finite. -/
namespace Falling
open Set Real

/-- A number that grows only at the rate `(r / v) v ^ (-r)` stays below a fixed multiple of its first value. -/
theorem slow {u u' : ℝ → ℝ} {a r l : ℝ} (a1 : 1 ≤ a) (r0 : 0 ≤ r) (l0 : 0 ≤ l) (d : ∀ v ∈ Ici a, HasDerivWithinAt u (u' v) (Ici a) v)
    (le : ∀ v ∈ Ici a, u' v ≤ r / v * v ^ (-r) * l * u v) (pos : ∀ v ∈ Ici a, 0 ≤ u v) {v : ℝ} (hv : a ≤ v) : u v ≤ u a * exp l := by
  have a0 : 0 < a := by linarith
  have v0 := a0.trans_le hv
  have D : ∀ t ∈ Ici a, HasDerivWithinAt (fun t => u t * exp (l * t ^ (-r))) (u' t * exp (l * t ^ (-r)) + u t * (exp (l * t ^ (-r)) * (l * (-r / t * t ^ (-r))))) (Ici a) t := fun t ht =>
    (d t ht).mul ((((Sinks.power (a0.trans_le ht)).const_mul l).exp).hasDerivWithinAt)
  have anti : AntitoneOn (fun t => u t * exp (l * t ^ (-r))) (Ici a) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a) (fun t ht => (D t ht).continuousWithinAt) (fun t ht => (D t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    have ht := interior_subset ht
    have k := mul_le_mul_of_nonneg_right (le t ht) (exp_pos (l * t ^ (-r))).le
    calc _ ≤ _ := add_le_add_right k _
      _ = 0 := by ring
  have h := anti (left_mem_Ici) (mem_Ici.mpr hv) hv
  have e1 : 1 ≤ exp (l * v ^ (-r)) := one_le_exp (mul_nonneg l0 (rpow_nonneg v0.le _))
  have e2 : exp (l * a ^ (-r)) ≤ exp l := by
    have : a ^ (-r) ≤ 1 := rpow_le_one_of_one_le_of_nonpos a1 (by linarith)
    exact exp_le_exp.mpr (by nlinarith)
  calc u v ≤ u v * exp (l * v ^ (-r)) := le_mul_of_one_le_right (pos v hv) e1
    _ ≤ u a * exp (l * a ^ (-r)) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left e2 (pos a left_mem_Ici)

/-- The bounds for the first and the second number. They depend only on the values at the start. -/
noncomputable def first (c N x : ℝ) : ℝ := (N + x) * exp c
noncomputable def second (c N x y : ℝ) : ℝ := ((1 + c) * first c N x + y) * exp (1 + 3 * c)

theorem first_nonneg {c N x : ℝ} (N0 : 0 ≤ N) (x0 : 0 ≤ x) : 0 ≤ first c N x := by unfold first; positivity
theorem first_ge {c N x : ℝ} (c0 : 0 ≤ c) (N0 : 0 ≤ N) (x0 : 0 ≤ x) : N + x ≤ first c N x := le_mul_of_one_le_right (by positivity) (one_le_exp c0)
theorem second_nonneg {c N x y : ℝ} (c0 : 0 ≤ c) (N0 : 0 ≤ N) (x0 : 0 ≤ x) (y0 : 0 ≤ y) : 0 ≤ second c N x y := by have := first_nonneg (c := c) N0 x0; unfold second; positivity
theorem first_mono {c N x N' x' : ℝ} (hN : N ≤ N') (hx : x ≤ x') : first c N x ≤ first c N' x' := by unfold first; gcongr
theorem second_mono {c N x y N' x' y' : ℝ} (c0 : 0 ≤ c) (hN : N ≤ N') (hx : x ≤ x') (hy : y ≤ y') : second c N x y ≤ second c N' x' y' := by
  have := first_mono (c := c) hN hx; unfold second; gcongr

variable {A A' B B' : ℝ → ℝ} {a c n q N : ℝ}

/-- `A` and `B` fall like the powers `-q` and `-2q` of the volume, apart from the pushes. -/
structure Pushed (A A' B B' : ℝ → ℝ) (a c n q N : ℝ) : Prop where
  a1 : 1 ≤ a
  c0 : 0 ≤ c
  q0 : 0 ≤ q
  qn : q ≤ n
  N0 : 0 ≤ N
  A0 : ∀ v ∈ Ici a, 0 ≤ A v
  B0 : ∀ v ∈ Ici a, 0 ≤ B v
  dA : ∀ v ∈ Ici a, HasDerivWithinAt A (A' v) (Ici a) v
  dB : ∀ v ∈ Ici a, HasDerivWithinAt B (B' v) (Ici a) v
  leA : ∀ v ∈ Ici a, A' v ≤ -(q / v) * A v + (n - q) / v * v ^ (-n) * (c * (v ^ (-q) * N + A v))
  leB : ∀ v ∈ Ici a, B' v ≤ -(2 * q / v) * B v + (n - q) / v * v ^ (-n) * (c * (v ^ (-q) * N + A v) + 3 * c * ((v ^ (-q)) ^ 2 * N + B v + c * v ^ (-n) * (v ^ (-q) * N + A v)) + B v)

theorem Pushed.first_le (h : Pushed A A' B B' a c n q N) {v : ℝ} (hv : a ≤ v) : N + v ^ q * A v ≤ first c N (a ^ q * A a) := by
  have a0 : 0 < a := by linarith [h.a1]
  refine slow (u := fun v => N + v ^ q * A v) (u' := fun v => q / v * v ^ q * A v + v ^ q * A' v) h.a1 (sub_nonneg.mpr h.qn) h.c0 (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) hv
  · exact (((Sinks.power (a0.trans_le ht)).hasDerivWithinAt).mul (h.dA t ht)).const_add N
  · have t0 := a0.trans_le ht
    have t1 : 1 ≤ t := h.a1.trans ht
    have X0 := rpow_pos_of_pos t0 q
    have e : t ^ (-q) * t ^ q = 1 := by rw [← rpow_add t0]; simp
    have A0 := h.A0 t ht
    have s : t ^ (-n) ≤ t ^ (-(n - q)) := rpow_le_rpow_of_exponent_le t1 (by linarith [h.q0])
    have r0 : 0 ≤ (n - q) / t := div_nonneg (sub_nonneg.mpr h.qn) t0.le
    have N0 := h.N0; have c0 := h.c0
    calc _ ≤ q / t * t ^ q * A t + t ^ q * (-(q / t) * A t + (n - q) / t * t ^ (-n) * (c * (t ^ (-q) * N + A t))) := add_le_add_left (mul_le_mul_of_nonneg_left (h.leA t ht) X0.le) _
      _ = (n - q) / t * t ^ (-n) * c * ((t ^ (-q) * t ^ q) * N + t ^ q * A t) := by ring
      _ ≤ _ := by rw [e, one_mul]; gcongr
  · have := h.A0 t ht; have := h.N0; have := a0.trans_le ht; positivity

theorem Pushed.second_le (h : Pushed A A' B B' a c n q N) {v : ℝ} (hv : a ≤ v) : (v ^ q) ^ 2 * B v ≤ second c N (a ^ q * A a) ((a ^ q) ^ 2 * B a) := by
  have a0 : 0 < a := by linarith [h.a1]
  have c0 := h.c0
  have N0 := h.N0
  set F := first c N (a ^ q * A a) with hF
  have F0 : 0 ≤ F := first_nonneg N0 (by have := h.A0 a left_mem_Ici; positivity)
  have key := slow (u := fun v => (1 + c) * F + (v ^ q) ^ 2 * B v) (u' := fun v => 2 * (v ^ q) * (q / v * v ^ q) * B v + (v ^ q) ^ 2 * B' v) (l := 1 + 3 * c) h.a1 (sub_nonneg.mpr h.qn) (by positivity) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) hv
  · exact (le_add_of_nonneg_left (by positivity)).trans key
  · refine ((((Sinks.power (p := q) (a0.trans_le ht)).pow 2).hasDerivWithinAt.mul (h.dB t ht)).const_add ((1 + c) * F)).congr_deriv ?_
    simp
  · have t0 := a0.trans_le ht
    have t1 : 1 ≤ t := h.a1.trans ht
    have X0 := rpow_pos_of_pos t0 q
    have e : t ^ (-q) * t ^ q = 1 := by rw [← rpow_add t0]; simp
    have eX : t ^ (-n) * t ^ q = t ^ (-(n - q)) := by rw [← rpow_add t0]; congr 1; ring
    have A0 := h.A0 t ht
    have B0 := h.B0 t ht
    have s : t ^ (-n) ≤ t ^ (-(n - q)) := rpow_le_rpow_of_exponent_le t1 (by linarith [h.q0])
    have s1 : t ^ (-n) ≤ 1 := rpow_le_one_of_one_le_of_nonpos t1 (by linarith [h.q0, h.qn])
    have s0 := rpow_pos_of_pos t0 (-n)
    have r0 : 0 ≤ (n - q) / t := div_nonneg (sub_nonneg.mpr h.qn) t0.le
    have k := h.first_le ht
    rw [← hF] at k
    have k' : N ≤ F := le_trans (le_add_of_nonneg_right (by positivity)) k
    set X := t ^ q with hX
    set ρ := t ^ (-(n - q)) with hρ
    have ρ0 : 0 ≤ ρ := s0.le.trans s
    have B1 : 0 ≤ X ^ 2 * B t := by positivity
    have k1 : t ^ (-n) * (c * X * (N + X * A t)) ≤ ρ * (c * F) := by
      calc _ = (t ^ (-n) * X) * (c * (N + X * A t)) := by ring
        _ ≤ _ := by rw [eX]; gcongr
    have k2 : t ^ (-n) * (3 * c * (N + X ^ 2 * B t)) ≤ ρ * (3 * c * (F + X ^ 2 * B t)) := by gcongr
    have k3 : t ^ (-n) * (3 * c * (c * t ^ (-n) * (X * (N + X * A t)))) ≤ ρ * (3 * c * (c * F)) := by
      calc _ = t ^ (-n) * ((t ^ (-n) * X) * (3 * c * (c * (N + X * A t)))) := by ring
        _ ≤ 1 * (ρ * (3 * c * (c * F))) := by rw [eX]; gcongr
        _ = _ := one_mul _
    have k4 : t ^ (-n) * (X ^ 2 * B t) ≤ ρ * (X ^ 2 * B t) := by gcongr
    calc _ ≤ 2 * X * (q / t * X) * B t + X ^ 2 * (-(2 * q / t) * B t + (n - q) / t * t ^ (-n) * (c * (t ^ (-q) * N + A t) + 3 * c * ((t ^ (-q)) ^ 2 * N + B t + c * t ^ (-n) * (t ^ (-q) * N + A t)) + B t)) := add_le_add_left (mul_le_mul_of_nonneg_left (h.leB t ht) (sq_nonneg X)) _
      _ = (n - q) / t * (t ^ (-n) * (c * X * ((t ^ (-q) * X) * N + X * A t)) + t ^ (-n) * (3 * c * ((t ^ (-q) * X) ^ 2 * N + X ^ 2 * B t)) + t ^ (-n) * (3 * c * (c * t ^ (-n) * (X * ((t ^ (-q) * X) * N + X * A t)))) + t ^ (-n) * (X ^ 2 * B t)) := by ring
      _ ≤ (n - q) / t * (ρ * (c * F) + ρ * (3 * c * (F + X ^ 2 * B t)) + ρ * (3 * c * (c * F)) + ρ * (X ^ 2 * B t)) := by
        rw [e, one_mul, one_pow, one_mul]; gcongr
      _ ≤ (n - q) / t * (ρ * ((1 + 3 * c) * ((1 + c) * F + X ^ 2 * B t))) := by
        gcongr
        have : 0 ≤ ρ * F := by positivity
        nlinarith
      _ = _ := by ring
  · have := h.B0 t ht; have := a0.trans_le ht; positivity

#print axioms slow
#print axioms Pushed.first_le
#print axioms Pushed.second_le
end Falling
