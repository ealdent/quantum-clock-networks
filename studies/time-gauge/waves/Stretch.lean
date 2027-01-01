import Exact

/- A gravitational wave that is stretched by the expansion: when it stops
   swinging, and when its amplitude dies down. -/
namespace Stretch
open Filter Topology Exact

/-- The speed of a length s^ℓ in the time with dτ/ds = s^(-q)/(2k). With d
    dimensions of space, ℓ = 2/d. -/
noncomputable def speed (k q ℓ s : ℝ) : ℝ := 2 * k * ℓ * s ^ (q + ℓ - 1)

theorem speed_is {k q ℓ s : ℝ} (k0 : 0 < k) (h : 0 < s) : HasDerivAt (fun s : ℝ => s ^ ℓ) (speed k q ℓ s * (s ^ (-q) / (2 * k))) s := by
  refine (power ℓ h).congr_deriv ?_
  have : s ^ (q + ℓ - 1) * s ^ (-q) = s ^ (ℓ - 1) := by rw [← Real.rpow_add h]; ring_nf
  rw [speed, ← this]; field_simp

/-- **The expansion speeds up exactly if q > 1 - ℓ.** -/
theorem speeds_up {k q ℓ : ℝ} (k0 : 0 < k) (l0 : 0 < ℓ) : StrictMonoOn (speed k q ℓ) (Set.Ioi 0) ↔ 1 - ℓ < q := by
  have c : 0 < 2 * k * ℓ := by positivity
  constructor
  · intro h
    by_contra n
    push_neg at n
    have := h (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr two_pos) one_lt_two
    simp only [speed, Real.one_rpow] at this
    have l := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith : q + ℓ - 1 ≤ 0)
    nlinarith
  · intro h s hs t ht st
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (Set.mem_Ioi.mp hs).le st (by linarith)) c

/-- A wave with the amplitude h, the momentum p and the wave number κ. -/
structure Swings (k q ℓ e κ : ℝ) (h p : ℝ → ℝ) : Prop where
  amp : ∀ s, 1 ≤ s → HasDerivAt h (e ^ 2 / k * s ^ (-q - 2) * p s) s
  mom : ∀ s, 1 ≤ s → HasDerivAt p (-(κ ^ 2 / k * s ^ (2 - 2 * ℓ - q) * h s)) s

/-- Its strength. -/
noncomputable def strength (ℓ e κ : ℝ) (h p : ℝ → ℝ) (s : ℝ) : ℝ := e ^ 2 * p s ^ 2 * s ^ (-(4 - 2 * ℓ)) + κ ^ 2 * h s ^ 2

theorem strength_nonneg {ℓ e κ : ℝ} {h p : ℝ → ℝ} {s : ℝ} (hs : 0 < s) : 0 ≤ strength ℓ e κ h p s := by
  have := Real.rpow_pos_of_pos hs (-(4 - 2 * ℓ))
  unfold strength; positivity

theorem strength_deriv {k q ℓ e κ : ℝ} {h p : ℝ → ℝ} (w : Swings k q ℓ e κ h p) {s : ℝ} (hs : 1 ≤ s) :
    HasDerivAt (strength ℓ e κ h p) (-((4 - 2 * ℓ) * (e ^ 2 * p s ^ 2 * s ^ (-(4 - 2 * ℓ)) / s))) s := by
  have s0 : 0 < s := by linarith
  have := (((w.mom s hs).pow 2).const_mul (e ^ 2)).mul (power (-(4 - 2 * ℓ)) s0) |>.add (((w.amp s hs).pow 2).const_mul (κ ^ 2))
  refine this.congr_deriv ?_
  have e1 : s ^ (2 - 2 * ℓ - q) * s ^ (-(4 - 2 * ℓ)) = s ^ (-q - 2) := by rw [← Real.rpow_add s0]; ring_nf
  have e2 : s ^ (-(4 - 2 * ℓ) - 1) = s ^ (-(4 - 2 * ℓ)) / s := by rw [Real.rpow_sub s0, Real.rpow_one]
  rw [e2]
  simp only [Pi.pow_apply]
  push_cast
  linear_combination (-(2 * e ^ 2 * p s * (κ ^ 2 / k) * h s)) * e1

/-- The strength never grows. -/
theorem weaker {k q ℓ e κ : ℝ} (l2 : ℓ < 2) {h p : ℝ → ℝ} (w : Swings k q ℓ e κ h p) {s t : ℝ} (hs : 1 ≤ s) (st : s ≤ t) :
    strength ℓ e κ h p t ≤ strength ℓ e κ h p s := by
  have anti : AntitoneOn (strength ℓ e κ h p) (Set.Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) (fun s h => (strength_deriv w h).continuousAt.continuousWithinAt)
      (fun s h => (strength_deriv w (interior_subset h)).differentiableAt.differentiableWithinAt) fun s h => ?_
    have h' : 1 ≤ s := interior_subset h
    have s0 : 0 < s := by linarith
    rw [(strength_deriv w h').deriv]
    have := Real.rpow_pos_of_pos s0 (-(4 - 2 * ℓ))
    have : 0 ≤ (4 - 2 * ℓ) * (e ^ 2 * p s ^ 2 * s ^ (-(4 - 2 * ℓ)) / s) := mul_nonneg (by linarith) (by positivity)
    linarith
  exact anti (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr (hs.trans st)) st

/-- **If the expansion speeds up, the wave stops swinging.** Its amplitude settles,
    and from the size s on it changes at most by a multiple of s^(1-ℓ-q),
    which goes to zero for large s. -/
theorem freezes {k q ℓ e κ : ℝ} (k0 : 0 < k) (e0 : 0 < e) (l2 : ℓ < 2) (q1 : 1 - ℓ < q) {h p : ℝ → ℝ} (w : Swings k q ℓ e κ h p) :
    ∃ L, Tendsto h atTop (𝓝 L) ∧ ∀ s, 1 ≤ s → |L - h s| ≤ e / k * Real.sqrt (strength ℓ e κ h p s) / (q + ℓ - 1) * s ^ (1 - ℓ - q) := by
  have q2 : 0 < q + ℓ - 1 := by linarith
  -- from s on, h moves at most by the change of G
  have step : ∀ s t, 1 ≤ s → s ≤ t → |h t - h s| ≤ e / k * Real.sqrt (strength ℓ e κ h p s) / (q + ℓ - 1) * s ^ (1 - ℓ - q) := fun s t hs st => by
    set M := Real.sqrt (strength ℓ e κ h p s) with hM
    have M0 : 0 ≤ M := Real.sqrt_nonneg _
    have rate : ∀ x, s ≤ x → |e ^ 2 / k * x ^ (-q - 2) * p x| ≤ e / k * M * x ^ (-ℓ - q) := fun x hx => by
      have x1 : 1 ≤ x := hs.trans hx
      have x0 : 0 < x := by linarith
      have b := weaker l2 w hs hx
      have P := Real.rpow_pos_of_pos x0 (-(2 - ℓ))
      have sq : (x ^ (-(2 - ℓ))) ^ 2 = x ^ (-(4 - 2 * ℓ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul x0.le]; norm_num; ring_nf
      have m1 : (e * |p x| * x ^ (-(2 - ℓ))) ≤ M := by
        refine Real.le_sqrt_of_sq_le ((le_of_eq ?_).trans ((le_add_of_nonneg_right (by positivity : 0 ≤ κ ^ 2 * h x ^ 2)).trans b))
        rw [mul_pow, mul_pow, sq_abs, sq]
      have ex : x ^ (-q - 2) = x ^ (-(2 - ℓ)) * x ^ (-ℓ - q) := by rw [← Real.rpow_add x0]; ring_nf
      have R := Real.rpow_pos_of_pos x0 (-ℓ - q)
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < e ^ 2 / k), abs_of_pos (Real.rpow_pos_of_pos x0 _), ex]
      calc e ^ 2 / k * (x ^ (-(2 - ℓ)) * x ^ (-ℓ - q)) * |p x| = e / k * (e * |p x| * x ^ (-(2 - ℓ))) * x ^ (-ℓ - q) := by ring
        _ ≤ _ := by gcongr
    have dG : ∀ x, s ≤ x → HasDerivAt (fun x => e / k * M / (q + ℓ - 1) * (s ^ (1 - ℓ - q) - x ^ (1 - ℓ - q))) (e / k * M * x ^ (-ℓ - q)) x := fun x hx => by
      have x0 : 0 < x := by linarith
      refine (((power (1 - ℓ - q) x0).const_sub (s ^ (1 - ℓ - q))).const_mul (e / k * M / (q + ℓ - 1))).congr_deriv ?_
      rw [show 1 - ℓ - q - 1 = -ℓ - q by ring]; field_simp; ring
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun x => h x - h s) (f' := fun x => e ^ 2 / k * x ^ (-q - 2) * p x) (a := s) (b := t)
      (B := fun x => e / k * M / (q + ℓ - 1) * (s ^ (1 - ℓ - q) - x ^ (1 - ℓ - q))) (B' := fun x => e / k * M * x ^ (-ℓ - q))
      (fun x hx => ((w.amp x (hs.trans hx.1)).sub_const (h s)).continuousAt.continuousWithinAt) (fun x hx => ((w.amp x (hs.trans hx.1)).sub_const (h s)).hasDerivWithinAt)
      (by simp) (fun x hx => (dG x hx.1).continuousAt.continuousWithinAt) (fun x hx => (dG x hx.1).hasDerivWithinAt) (fun x hx => by rw [Real.norm_eq_abs]; exact rate x hx.1)
      (Set.right_mem_Icc.mpr st)
    rw [Real.norm_eq_abs] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := Real.rpow_nonneg (by linarith : 0 ≤ t) (1 - ℓ - q)
    linarith
  have M1 : ∀ s, 1 ≤ s → Real.sqrt (strength ℓ e κ h p s) ≤ Real.sqrt (strength ℓ e κ h p 1) := fun s hs => Real.sqrt_le_sqrt (weaker l2 w le_rfl hs)
  have small : Tendsto (fun s : ℝ => e / k * Real.sqrt (strength ℓ e κ h p 1) / (q + ℓ - 1) * s ^ (1 - ℓ - q)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop q2).const_mul (e / k * Real.sqrt (strength ℓ e κ h p 1) / (q + ℓ - 1))
    rw [mul_zero] at this
    exact this.congr fun s => by ring_nf
  have cau : CauchySeq h := by
    rw [Metric.cauchySeq_iff']
    intro ε ε0
    obtain ⟨S, hS1, hS2⟩ := ((small.eventually_lt_const ε0).and (eventually_ge_atTop 1)).exists
    refine ⟨S, fun t ht => ?_⟩
    rw [Real.dist_eq]
    refine ((step S t hS2 ht).trans ?_).trans_lt hS1
    have := M1 S hS2
    have := Real.rpow_nonneg (by linarith : 0 ≤ S) (1 - ℓ - q)
    gcongr
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete cau
  refine ⟨L, hL, fun s hs => le_of_tendsto (hL.sub_const (h s)).abs ?_⟩
  filter_upwards [eventually_ge_atTop s] with t ht
  exact step s t hs ht

/-- **If the expansion does not speed up, the amplitude dies down.** The wave
    swings on, and what it stretches goes to zero. -/
theorem dies_down {k q ℓ e κ : ℝ} (k0 : 0 < k) (e0 : 0 < e) (κ0 : 0 < κ) (l2 : ℓ < 2) (q1 : q ≤ 1 - ℓ) {h p : ℝ → ℝ} (w : Swings k q ℓ e κ h p) :
    Tendsto h atTop (𝓝 0) := by
  set m := 4 - 2 * ℓ with hm
  have m0 : 0 < m := by linarith
  set b := 3 - 2 * ℓ - q with hb
  set N := e ^ 2 / k + b ^ 2 * k / (2 * κ ^ 2) with hN
  have N0 : 0 < N := by positivity
  set δ := min (κ * e) (m * e ^ 2 / (2 * N)) with hδ
  have δ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have δ1 : δ ≤ κ * e := min_le_left _ _
  have δ2 : δ * N ≤ m * e ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (κ * e) (m * e ^ 2 / (2 * N))) N0.le
    refine this.trans (le_of_eq ?_); field_simp
  -- a second quantity that falls like a power
  let X : ℝ → ℝ := fun s => h s * p s * s ^ (-b)
  let W : ℝ → ℝ := fun s => strength ℓ e κ h p s + δ * X s
  have dX : ∀ s, 1 ≤ s → HasDerivAt X ((e ^ 2 / k * (p s ^ 2 * s ^ (-m)) - κ ^ 2 / k * h s ^ 2 - b * X s) / s) s := fun s hs => by
    have s0 : 0 < s := by linarith
    refine (((w.amp s hs).mul (w.mom s hs)).mul (power (-b) s0)).congr_deriv ?_
    have e1 : s ^ (-q - 2) * s ^ (-b) = s ^ (-m) / s := by rw [← Real.rpow_add s0, ← Real.rpow_sub_one s0.ne']; congr 1; rw [hb, hm]; ring
    have e2 : s ^ (2 - 2 * ℓ - q) * s ^ (-b) = 1 / s := by rw [← Real.rpow_add s0, one_div, ← Real.rpow_neg_one]; congr 1; rw [hb]; ring
    have e3 : s ^ (-b - 1) = s ^ (-b) / s := by rw [Real.rpow_sub s0, Real.rpow_one]
    simp only [X, Pi.mul_apply]
    rw [e3]
    linear_combination (e ^ 2 / k * p s ^ 2) * e1 - (κ ^ 2 / k * h s ^ 2) * e2
  -- the size of the mixed term
  have mix : ∀ s, 1 ≤ s → |X s| ≤ |h s| * (|p s| * s ^ (-(m / 2))) := fun s hs => by
    have s0 : 0 < s := by linarith
    simp only [X]
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos s0 _), mul_assoc]
    have := less hs (show -b ≤ -(m / 2) by rw [hb, hm]; linarith)
    gcongr
  have half2 : ∀ s : ℝ, 0 < s → (s ^ (-(m / 2))) ^ 2 = s ^ (-m) := fun s s0 => by rw [← Real.rpow_natCast, ← Real.rpow_mul s0.le]; norm_num
  have str : ∀ s : ℝ, 0 < s → strength ℓ e κ h p s = e ^ 2 * (|p s| * s ^ (-(m / 2))) ^ 2 + κ ^ 2 * |h s| ^ 2 := fun s s0 => by
    rw [strength, mul_pow, sq_abs, sq_abs, half2 s s0, ← hm]; ring
  have near : ∀ s, 1 ≤ s → δ * |X s| ≤ strength ℓ e κ h p s / 2 := fun s hs => by
    have s0 : 0 < s := by linarith
    rw [str s s0]
    set P := |p s| * s ^ (-(m / 2))
    have P0 : 0 ≤ P := by positivity
    calc δ * |X s| ≤ κ * e * (|h s| * P) := mul_le_mul δ1 (mix s hs) (abs_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg (e * P - κ * |h s|)]
  have W1 : ∀ s, 1 ≤ s → strength ℓ e κ h p s ≤ 2 * W s := fun s hs => by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (X s)) δ0.le
    have := near s hs
    simp only [W]; linarith
  have W2 : ∀ s, 1 ≤ s → W s ≤ 2 * strength ℓ e κ h p s := fun s hs => by
    have := mul_le_mul_of_nonneg_left (le_abs_self (X s)) δ0.le
    have := near s hs
    have := strength_nonneg (ℓ := ℓ) (e := e) (κ := κ) (h := h) (p := p) (by linarith : 0 < s)
    simp only [W]; linarith
  let ν := min (m / 4) (δ / (4 * k))
  have ν0 : 0 < ν := lt_min (by positivity) (by positivity)
  let W' : ℝ → ℝ := fun s => -(m * (e ^ 2 * p s ^ 2 * s ^ (-m) / s)) + δ * ((e ^ 2 / k * (p s ^ 2 * s ^ (-m)) - κ ^ 2 / k * h s ^ 2 - b * X s) / s)
  have dW : ∀ s, 1 ≤ s → HasDerivAt W (W' s) s := fun s hs => (strength_deriv w hs).add ((dX s hs).const_mul δ)
  have fall : ∀ s, 1 ≤ s → W' s * s ≤ -(ν * W s) := fun s hs => by
    have s0 : 0 < s := by linarith
    set P := |p s| * s ^ (-(m / 2)) with hP
    have P0 : 0 ≤ P := by positivity
    have P2 : p s ^ 2 * s ^ (-m) = P ^ 2 := by rw [hP, mul_pow, sq_abs, half2 s s0]
    have eq : W' s * s = -(m * (e ^ 2 * P ^ 2)) + δ * (e ^ 2 / k * P ^ 2 - κ ^ 2 / k * |h s| ^ 2 - b * X s) := by
      simp only [W']; rw [sq_abs, ← P2]; field_simp
    have y1 : -(b * X s) ≤ κ ^ 2 / (2 * k) * |h s| ^ 2 + b ^ 2 * k / (2 * κ ^ 2) * P ^ 2 := by
      have a1 : -(b * X s) ≤ |b| * (|h s| * P) := by
        calc -(b * X s) ≤ |b * X s| := neg_le_abs _
          _ = |b| * |X s| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (mix s hs) (abs_nonneg _)
      have a2 : κ ^ 2 / (2 * k) * |h s| ^ 2 + b ^ 2 * k / (2 * κ ^ 2) * P ^ 2 - |b| * (|h s| * P) = (κ ^ 2 * |h s| - |b| * k * P) ^ 2 / (2 * k * κ ^ 2) := by
        have : |b| ^ 2 = b ^ 2 := sq_abs b
        field_simp; rw [← this]; ring
      have a3 : 0 ≤ (κ ^ 2 * |h s| - |b| * k * P) ^ 2 / (2 * k * κ ^ 2) := by positivity
      linarith
    have y2 : W' s * s ≤ -(m * e ^ 2 / 2) * P ^ 2 - δ * (κ ^ 2 / (2 * k)) * |h s| ^ 2 := by
      rw [eq]
      have z1 := mul_le_mul_of_nonneg_left y1 δ0.le
      have z2 := mul_le_mul_of_nonneg_right δ2 (sq_nonneg P)
      have z3 : δ * N * P ^ 2 = δ * (e ^ 2 / k * P ^ 2) + δ * (b ^ 2 * k / (2 * κ ^ 2) * P ^ 2) := by rw [hN]; ring
      have z4 : κ ^ 2 / k = 2 * (κ ^ 2 / (2 * k)) := by field_simp
      rw [z4]
      linarith
    have y3 : ν * W s ≤ m * e ^ 2 / 2 * P ^ 2 + δ * (κ ^ 2 / (2 * k)) * |h s| ^ 2 := by
      have := mul_le_mul_of_nonneg_left (W2 s hs) ν0.le
      rw [str s s0, ← hP] at this
      have u1 := mul_le_mul_of_nonneg_right (min_le_left (m / 4) (δ / (4 * k))) (by positivity : 0 ≤ 2 * (e ^ 2 * P ^ 2))
      have u2 := mul_le_mul_of_nonneg_right (min_le_right (m / 4) (δ / (4 * k))) (by positivity : 0 ≤ 2 * (κ ^ 2 * |h s| ^ 2))
      have u3 : δ / (4 * k) * (2 * (κ ^ 2 * |h s| ^ 2)) = δ * (κ ^ 2 / (2 * k)) * |h s| ^ 2 := by field_simp; norm_num
      have u4 : m / 4 * (2 * (e ^ 2 * P ^ 2)) = m * e ^ 2 / 2 * P ^ 2 := by ring
      rw [u3] at u2
      rw [u4] at u1
      calc ν * W s ≤ _ := this
        _ = ν * (2 * (e ^ 2 * P ^ 2)) + ν * (2 * (κ ^ 2 * |h s| ^ 2)) := by ring
        _ ≤ _ := add_le_add u1 u2
    linarith
  have anti : AntitoneOn (fun s => s ^ ν * W s) (Set.Ici 1) := by
    have d : ∀ s, 1 ≤ s → HasDerivAt (fun s => s ^ ν * W s) (ν * s ^ (ν - 1) * W s + s ^ ν * W' s) s := fun s hs => (power ν (by linarith)).mul (dW s hs)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) (fun s h => (d s h).continuousAt.continuousWithinAt) (fun s h => (d s (interior_subset h)).differentiableAt.differentiableWithinAt) fun s h => ?_
    have h' : 1 ≤ s := interior_subset h
    have s0 : 0 < s := by linarith
    rw [(d s h').deriv, Real.rpow_sub s0, Real.rpow_one]
    have r := Real.rpow_pos_of_pos s0 ν
    have : ν * (s ^ ν / s) * W s + s ^ ν * W' s = s ^ ν / s * (ν * W s + W' s * s) := by field_simp
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [fall s h'])
  have lim : Tendsto (fun s : ℝ => 2 * W 1 / κ ^ 2 * s ^ (-ν)) atTop (𝓝 0) := by simpa using (tendsto_rpow_neg_atTop ν0).const_mul (2 * W 1 / κ ^ 2)
  have sqz : Tendsto (fun s => h s ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun s => sq_nonneg _) ?_ lim
    filter_upwards [eventually_ge_atTop 1] with s hs
    have s0 : 0 < s := by linarith
    have a1 := anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    simp only [Real.one_rpow, one_mul] at a1
    have a2 := W1 s hs
    have a3 : κ ^ 2 * h s ^ 2 ≤ strength ℓ e κ h p s := by
      have := Real.rpow_pos_of_pos s0 (-(4 - 2 * ℓ))
      unfold strength; have : 0 ≤ e ^ 2 * p s ^ 2 * s ^ (-(4 - 2 * ℓ)) := by positivity
      linarith
    have r := Real.rpow_pos_of_pos s0 ν
    have a4 : W s ≤ W 1 * s ^ (-ν) := by rw [Real.rpow_neg s0.le, ← div_eq_mul_inv, le_div_iff₀ r]; linarith
    have a5 : 2 * W 1 / κ ^ 2 * s ^ (-ν) = 2 * (W 1 * s ^ (-ν)) / κ ^ 2 := by ring
    rw [a5, le_div_iff₀ (by positivity)]
    linarith
  have := sqz.sqrt
  rw [Real.sqrt_zero] at this
  simp only [Real.sqrt_sq_eq_abs] at this
  exact (tendsto_zero_iff_abs_tendsto_zero h).mpr this

#print axioms speed_is
#print axioms speeds_up
#print axioms strength_deriv
#print axioms weaker
#print axioms freezes
#print axioms dies_down
end Stretch
