import Softly
import Truelight
import Digital
import Mathlib.Analysis.Real.Pi.Bounds

/- **How many quanta are enough?** `Truelight.true_limit` says that matter in light obeys Schrödinger's equation with a moving classical wave, in the histories of every state that never changes, if the light has enough quanta. It does not say how many. The errors there fall only like the sixth root of the number of quanta: for one percent in the time in which a wave in tune with an atom takes it from the lower level to the upper one, about `7 · 10 ^ 22` quanta would be needed. The reason is the way in which the state is divided. The edges of the divisions are sharp, and every sharp edge costs something. Here all edges are soft (`Softly`, and `arc` below). Then the errors fall like the fourth root, and `enough` says in numbers how many quanta are enough. These bounds are still not the best possible. -/
namespace Fewquanta
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight ContinuousLinearMap
open Histories hiding push
open Accord hiding only
open Stored Waveclocks Overtones Travels Anyroom MeasureTheory
open Atomlight Truecounts Strength
open Truelight

section arcs

/-- **A window with soft edges.** It is one at `a` and zero outside `a - 1` and `a + 1`. In between it is a quarter of a wave. -/
noncomputable def arc (a : ℕ) (u : ℝ) : ℝ := Real.sin (Real.pi / 2 * clamp (u - a + 1)) * Real.cos (Real.pi / 2 * clamp (u - a))

theorem arc_far {a : ℕ} {u : ℝ} (h : arc a u ≠ 0) : |u - a| ≤ 1 := by
  by_contra c
  rw [abs_le, not_and_or, not_le, not_le] at c
  rcases c with c | c
  · exact h (by rw [arc, clamp_low (by linarith : u - a + 1 ≤ 0), mul_zero, Real.sin_zero, zero_mul])
  · exact h (by rw [arc, clamp_high c.le, mul_one, Real.cos_pi_div_two, mul_zero])

/-- The square of a window is the difference of two steps. -/
theorem arc_sq (a : ℕ) (u : ℝ) : arc a u ^ 2 = Real.sin (Real.pi / 2 * clamp (u - a + 1)) ^ 2 - Real.sin (Real.pi / 2 * clamp (u - ((a + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
  rw [show u - ((a + 1 : ℕ) : ℝ) + 1 = u - a by push_cast; ring, arc, mul_pow, Real.cos_sq']
  rcases le_total (u - a) 0 with h | h
  · rw [clamp_low h, mul_zero, Real.sin_zero]
    ring
  · rw [clamp_high (by linarith : 1 ≤ u - a + 1), mul_one, Real.sin_pi_div_two]
    ring

/-- The squares of the windows add up to one between `0` and `m`. -/
theorem arc_sum (m : ℕ) {u : ℝ} (u0 : 0 ≤ u) (um : u ≤ m) : ∑ a ∈ Finset.range (m + 1), arc a u ^ 2 = 1 := by
  rw [Finset.sum_congr rfl fun a _ => arc_sq a u, Finset.sum_range_sub' (fun a : ℕ => Real.sin (Real.pi / 2 * clamp (u - (a : ℕ) + 1)) ^ 2)]
  have h1 : clamp (u - ((0 : ℕ) : ℝ) + 1) = 1 := clamp_high (by push_cast; linarith)
  have h2 : clamp (u - ((m + 1 : ℕ) : ℝ) + 1) = 0 := clamp_low (by push_cast; linarith)
  rw [h1, h2, mul_one, Real.sin_pi_div_two, mul_zero, Real.sin_zero]
  norm_num

theorem sin_near (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h := (Complex.abs_im_le_norm _).trans (Digital.turn_near x y)
  simpa [turn, Complex.exp_ofReal_mul_I_im] using h

theorem cos_near (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := (Complex.abs_re_le_norm _).trans (Digital.turn_near x y)
  simpa [turn, Complex.exp_ofReal_mul_I_re] using h

theorem arc_near (a : ℕ) (u v : ℝ) : |arc a v - arc a u| ≤ Real.pi / 2 * (|clamp (v - a + 1) - clamp (u - a + 1)| + |clamp (v - a) - clamp (u - a)|) := by
  set s := Real.sin (Real.pi / 2 * clamp (v - a + 1)) with hs
  set s' := Real.sin (Real.pi / 2 * clamp (u - a + 1)) with hs'
  set c := Real.cos (Real.pi / 2 * clamp (v - a)) with hc
  set c' := Real.cos (Real.pi / 2 * clamp (u - a)) with hc'
  have p0 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have e : arc a v - arc a u = (s - s') * c + s' * (c - c') := by
    show s * c - s' * c' = _
    ring
  have h1 : |s - s'| ≤ Real.pi / 2 * |clamp (v - a + 1) - clamp (u - a + 1)| := (sin_near _ _).trans_eq (by rw [← mul_sub, abs_mul, abs_of_nonneg p0])
  have h2 : |c - c'| ≤ Real.pi / 2 * |clamp (v - a) - clamp (u - a)| := (cos_near _ _).trans_eq (by rw [← mul_sub, abs_mul, abs_of_nonneg p0])
  rw [e, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h1
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans h2

/-- **All windows together change slowly:** in the sum of the squares by the square of the step, not by the step itself as for sharp edges. -/
theorem arc_step (m : ℕ) {u v : ℝ} (u0 : 0 ≤ u) (h : u ≤ v) : ∑ a ∈ Finset.range (m + 1), (arc a v - arc a u) ^ 2 ≤ (Real.pi * (v - u)) ^ 2 := by
  have e : ∀ a : ℕ, |arc a v - arc a u| ≤ Real.pi / 2 * ((clamp (v + 1 - a) - clamp (u + 1 - a)) + (clamp (v - a) - clamp (u - a))) := fun a => by
    have p1 : clamp (u - a + 1) ≤ clamp (v - a + 1) := clamp_mono (by linarith)
    have p2 : clamp (u - a) ≤ clamp (v - a) := clamp_mono (by linarith)
    have h := arc_near a u v
    rwa [abs_of_nonneg (sub_nonneg.mpr p1), abs_of_nonneg (sub_nonneg.mpr p2), show v - (a : ℝ) + 1 = v + 1 - a by ring, show u - (a : ℝ) + 1 = u + 1 - a by ring] at h
  have total : ∑ a ∈ Finset.range (m + 1), |arc a v - arc a u| ≤ Real.pi * (v - u) := by
    refine (Finset.sum_le_sum fun a _ => e a).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, clamp_sum m (by linarith : 0 ≤ v + 1), clamp_sum m (by linarith : 0 ≤ u + 1), clamp_sum m (u0.trans h), clamp_sum m u0]
    have x := min_step (c := (m : ℝ) + 1) (add_le_add_right h 1)
    have y := min_step (c := (m : ℝ) + 1) h
    nlinarith [Real.pi_pos]
  have n0 : 0 ≤ ∑ a ∈ Finset.range (m + 1), |arc a v - arc a u| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine le_trans ?_ (pow_le_pow_left₀ n0 total 2)
  rw [pow_two, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun a => |arc a v - arc a u|) (fun _ _ => abs_nonneg _) ha) (abs_nonneg _)

theorem arc_row (m : ℕ) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : ∑ j : Fin (m + 1), arc j (m * x) ^ 2 = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun a => arc a (m * x) ^ 2) (m + 1)]
  exact arc_sum m (mul_nonneg (Nat.cast_nonneg m) x0) (mul_le_of_le_one_right (Nat.cast_nonneg m) x1)

end arcs

section views
variable {κ : Type*} (N : κ → ℕ) (s : Finset κ) (m : ℕ)

/-- **A window with soft edges for the strengths of all waves of `s`.** For each wave the answer `a` names one of the numbers `0, 1 / m, …, 1`. -/
noncomputable def view (a : Fin s.card → Fin (m + 1)) (n : κ →₀ ℕ) : ℝ := ∏ i, arc (a i) (m * root (N (s.equivFin.symm i)) (n (s.equivFin.symm i)))

theorem view_unity (n : κ →₀ ℕ) : ∑ a, view N s m a n ^ 2 = 1 :=
  prod_unity (fun i (j : Fin (m + 1)) => arc j (m * root (N (s.equivFin.symm i)) (n (s.equivFin.symm i)))) fun _ => arc_row m (root_nonneg _ _) (root_le_one _ _)

/-- One more quantum in the wave `k` changes the windows by at most `π m √(1 / N k)` in the mean square. -/
theorem view_step [DecidableEq κ] {k : κ} (hk : k ∈ s) (n : κ →₀ ℕ) : ∑ a, (view N s m a (n + Finsupp.single k 1) - view N s m a n) ^ 2 ≤ (Real.pi * (m * √(1 / N k))) ^ 2 := by
  have same : ∀ i, i ≠ s.equivFin ⟨k, hk⟩ → (fun j : Fin (m + 1) => arc j (m * root (N (s.equivFin.symm i)) ((n + Finsupp.single k 1 : κ →₀ ℕ) (s.equivFin.symm i)))) = fun j : Fin (m + 1) => arc j (m * root (N (s.equivFin.symm i)) (n (s.equivFin.symm i))) := fun i hi => by
    have ne : k ≠ (s.equivFin.symm i : κ) := fun e => hi ((Equiv.apply_eq_iff_eq_symm_apply s.equivFin).mpr (Subtype.ext e)).symm
    rw [Finsupp.add_apply, Finsupp.single_apply, if_neg ne, add_zero]
  have st := prod_step (fun i (j : Fin (m + 1)) => arc j (m * root (N (s.equivFin.symm i)) (n (s.equivFin.symm i)))) (fun i (j : Fin (m + 1)) => arc j (m * root (N (s.equivFin.symm i)) ((n + Finsupp.single k 1 : κ →₀ ℕ) (s.equivFin.symm i)))) (s.equivFin ⟨k, hk⟩) same fun _ => arc_row m (root_nonneg _ _) (root_le_one _ _)
  refine (le_of_eq st).trans ?_
  simp only [Equiv.symm_apply_apply, Finsupp.add_apply, Finsupp.single_eq_same]
  have lo : root (N k) (n k) ≤ root (N k) (n k + 1) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast (min_le_min_right (N k) (Nat.le_add_right (n k) 1))) (Nat.cast_nonneg _))
  have hi := root_step (N k) (n k) 1
  rw [abs_of_nonneg (sub_nonneg.mpr lo), Nat.cast_one] at hi
  rw [Fin.sum_univ_eq_sum_range (fun a => (arc a (m * root (N k) (n k + 1)) - arc a (m * root (N k) (n k))) ^ 2) (m + 1)]
  refine (arc_step m (mul_nonneg (Nat.cast_nonneg m) (root_nonneg _ _)) (mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg m))).trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le (by rw [← mul_sub]; exact mul_nonneg m0 (sub_nonneg.mpr lo))) (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le) 2
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left hi m0

theorem view_win [DecidableEq κ] (hm : m ≠ 0) (a : Fin s.card → Fin (m + 1)) {k : κ} (hk : k ∈ s) (n : κ →₀ ℕ) (h : view N s m a n ≠ 0) : |root (N k) (n k) - level s m a k| ≤ 1 / m := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  unfold view at h
  have f := Finset.prod_ne_zero_iff.mp h (s.equivFin ⟨k, hk⟩) (Finset.mem_univ _)
  simp only [Equiv.symm_apply_apply] at f
  have far := arc_far f
  have e : root (N k) (n k) - level s m a k = (m * root (N k) (n k) - (a (s.equivFin ⟨k, hk⟩) : ℕ)) / m := by
    rw [level, dif_pos hk]
    field_simp
  rw [e, abs_div, abs_of_pos m0]
  exact div_le_div_of_nonneg_right far m0.le

end views

section light
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- **`Truelight.any_light` with soft edges.** The state is any state of light and matter that never changes. It is a mixture of finitely many histories. In each of them every wave has a phase and an amplitude and goes on at its frequency, and the matter obeys Schrödinger's equation with the force of this classical wave.

Choose two numbers `l` and `m`. `η` is at least every `√(1 / N k)`. With `γ = π m η` and `ν = 2 T G (2 l η + γ)`, the hands are sharp up to `y = 3 / l + γ + 2 ν`, the strengths up to `z = 1 / m + 2 ν`, and the matter follows its law up to `t · 2 G (y + z)`, all in the mean square over the histories. In `any_light` there is `2 / √L` in place of `3 / l` and `√(2 m η)` in place of `π m η`. -/
theorem soft_light [DecidableEq κ] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (hU : Evolves (law f R) U fun _ => glow g N s) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ)
    {l : ℕ} (hl : l ≠ 0) {m : ℕ} (hm : m ≠ 0) {η T : ℝ} (hη : ∀ k ∈ s, √(1 / N k) ≤ η) (n0 : 0 ≤ η) (T0 : 0 ≤ T)
    {G γ ν y z : ℝ} (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (hγ : γ = Real.pi * (m * η)) (hν : ν = T * (G * (2 * (2 * l * η + γ)))) (hy : y = 3 / l + γ + 2 * ν) (hz : z = 1 / m + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), (∀ j k, ‖w j k‖ = 1) ∧ (∀ j k, 0 ≤ ρ j k ∧ ρ j k ≤ 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ k ∈ s, ∑ j, ‖dim k (N k) (U t (χ j)) - (ρ j k : ℂ) • U t (χ j)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : W →L[ℂ] W, ‖∑ j, ⟪U t (χ j), beside B (U t (χ j))⟫_ℂ - ⟪Φ, beside B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      ∀ μ : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (μ j) (drive g (fun k => -f k) s fun k => ρ j k * w j k)) → ∑ j, ‖U t (χ j) - law f (μ j) t (χ j)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have γ0 : 0 ≤ γ := by rw [hγ]; positivity
  have G0 : 0 ≤ G := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hG
  have ν0 : 0 ≤ ν := by rw [hν]; positivity
  have h1 : ∀ a n, |view N s m a n| ≤ 1 := fun a n => abs_le_of_unity (view_unity N s m n) a
  have ρ1 : ∀ a k, |level s m a k| ≤ 1 := fun a k => abs_le.mpr ⟨by linarith [(level_bounds s m a k).1], (level_bounds s m a k).2⟩
  have step : ∀ k ∈ s, ∀ n, ∑ a, (view N s m a (n + Finsupp.single k 1) - view N s m a n) ^ 2 ≤ γ ^ 2 := fun k hk n => (view_step N s m hk n).trans (by
    rw [hγ]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hη k hk) m0.le) Real.pi_pos.le) 2)
  have hS := true_strong (f := f) (R := R) g N s hη hU
  have hQ := sorts_light (f := f) (R := R) g N s (view N s m) h1 (view_unity N s m) step
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := hS.matter_by hQ γ0 n0 one rest (by positivity) (Softly.divides hS hl one) le_rfl T0 (fun k _ => (norm_eq_zero.mpr (sub_eq_zero.mpr (dim_whole k (N k) Φ))).le) ρ1 (by positivity : (0 : ℝ) ≤ 1 / m) (fun a k hk x => shade_window (view N s m a) (h1 a) k (N k) (fun n h => view_win N s m hm a hk n h) x) ((Finset.sum_le_sum fun k _ => beside_norm _).trans hG) (hν.trans (by push_cast; ring)) hy hz
  refine ⟨J × (Fin s.card → Fin (m + 1)), inferInstance, χ, fun x => w x.1, fun x => level s m x.2, fun x k => w1 x.1 k, fun x k => level_bounds s m x.2 k, sum, fun t t0 tT => ?_⟩
  obtain ⟨a, c, d, e⟩ := all t t0 tT
  refine ⟨a, c, fun B => ?_, fun μ hμ => e (fun x => law f (μ x)) fun x => ?_⟩
  · exact (d (beside B) (fun k _ => by rw [hand_take]; exact (beside_put _ _).eq) fun a => (weigh_beside B).symm).trans (mul_le_mul_of_nonneg_left (beside_norm B) (by positivity))
  · have := carry (f := f) (hμ x) (fun t => drive_le g _ s (fun k => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, w1, mul_one]; exact ρ1 x.2 k) t) fun t => by rw [beside_star, (hμ x).sym]
    simpa only [beside_drive] using this

omit [Countable κ] [CompleteSpace W] in
/-- The numbers for `enough`. -/
theorem sizes {T G a : ℝ} (T0 : 0 ≤ T) (G0 : 0 ≤ G) (ha : T * G ≤ a) {m : ℝ} (m0 : 0 < m) :
    2 * (T * (G * (2 * (2 * (3 * m) * (1 / (40 * (1 + a) * m ^ 2)) + Real.pi * (m * (1 / (40 * (1 + a) * m ^ 2))))))) ≤ 23 / 25 / m ∧ Real.pi * (m * (1 / (40 * (1 + a) * m ^ 2))) ≤ 2 / 25 / m := by
  have a0 : 0 ≤ a := (mul_nonneg T0 G0).trans ha
  have pi := Real.pi_lt_d2
  have p0 := Real.pi_pos
  have e1 : 2 * (T * (G * (2 * (2 * (3 * m) * (1 / (40 * (1 + a) * m ^ 2)) + Real.pi * (m * (1 / (40 * (1 + a) * m ^ 2))))))) = (T * G) * (6 + Real.pi) / (10 * (1 + a)) / m := by
    field_simp
    ring
  have e2 : Real.pi * (m * (1 / (40 * (1 + a) * m ^ 2))) = Real.pi / (40 * (1 + a)) / m := by
    field_simp
  rw [e1, e2]
  refine ⟨div_le_div_of_nonneg_right ?_ m0.le, div_le_div_of_nonneg_right ?_ m0.le⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 6 + Real.pi)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- **How many quanta are enough.** Let `G` be the strength of the interaction, `T` the time, and `T G ≤ a`. A wave in tune with an atom takes it from the lower level to the upper one in a time with `T G = π / 2`. Choose a whole number `m`. If every wave is measured in units of at least `(40 (1 + a) m ^ 2) ^ 2` quanta, then in the histories of every state `Φ` that never changes, up to the time `T`:

* the hand of every wave points at a number that turns at the frequency of the wave, up to `2 / m`;
* the strength of every wave is a number, up to `2 / m`;
* the mixture shows of the matter what `Φ` shows, up to `‖B‖ / m`;
* the matter obeys Schrödinger's equation with the force of this classical wave, up to `8 G t / m`.

All errors are in the mean square over the histories. For `a = π / 2` and an error of `8 a / m` of one percent, about `3 · 10 ^ 16` quanta are enough. For ten percent it is about `3 · 10 ^ 12`. -/
theorem enough [DecidableEq κ] {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (hU : Evolves (law f R) U fun _ => glow g N s) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ)
    {T G a : ℝ} (T0 : 0 ≤ T) (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (ha : T * G ≤ a) {m : ℕ} (hm : m ≠ 0) (many : ∀ k ∈ s, (40 * (1 + a) * m ^ 2) ^ 2 ≤ N k) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ), (∀ j k, ‖w j k‖ = 1) ∧ (∀ j k, 0 ≤ ρ j k ∧ ρ j k ≤ 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ (2 / m) ^ 2) ∧
      (∀ k ∈ s, ∑ j, ‖dim k (N k) (U t (χ j)) - (ρ j k : ℂ) • U t (χ j)‖ ^ 2 ≤ (2 / m) ^ 2) ∧
      (∀ B : W →L[ℂ] W, ‖∑ j, ⟪U t (χ j), beside B (U t (χ j))⟫_ℂ - ⟪Φ, beside B Φ⟫_ℂ‖ ≤ ‖B‖ / m) ∧
      ∀ μ : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (μ j) (drive g (fun k => -f k) s fun k => ρ j k * w j k)) → ∑ j, ‖U t (χ j) - law f (μ j) t (χ j)‖ ^ 2 ≤ (8 * G * t / m) ^ 2 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have G0 : 0 ≤ G := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hG
  have a0 : 0 ≤ a := (mul_nonneg T0 G0).trans ha
  have x0 : 0 < 40 * (1 + a) * (m : ℝ) ^ 2 := by positivity
  have hη : ∀ k ∈ s, √(1 / N k) ≤ 1 / (40 * (1 + a) * (m : ℝ) ^ 2) := fun k hk => by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (many k hk)
  obtain ⟨b1, b2⟩ := sizes T0 G0 ha m0
  obtain ⟨J, i, χ, w, ρ, w1, ρ1, sum, all⟩ := soft_light g N s hU one rest (l := 3 * m) (by omega) hm hη (by positivity) T0 hG rfl rfl rfl rfl
  push_cast at all
  set γ := Real.pi * ((m : ℝ) * (1 / (40 * (1 + a) * (m : ℝ) ^ 2))) with hγ
  set ν := T * (G * (2 * (2 * (3 * (m : ℝ)) * (1 / (40 * (1 + a) * (m : ℝ) ^ 2)) + γ))) with hν
  have γ0 : 0 ≤ γ := by positivity
  have ν0 : 0 ≤ ν := by positivity
  have e3 : 3 / (3 * (m : ℝ)) = 1 / m := by field_simp
  have y2 : 3 / (3 * (m : ℝ)) + γ + 2 * ν ≤ 2 / m := by
    rw [e3]
    refine (add_le_add (add_le_add le_rfl b2) b1).trans_eq ?_
    field_simp
    norm_num
  have z2 : 1 / (m : ℝ) + 2 * ν ≤ 2 / m := by
    refine (add_le_add le_rfl b1).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) m0.le
  refine ⟨J, i, χ, w, ρ, w1, ρ1, sum, fun t t0 tT => ?_⟩
  obtain ⟨A, C, D, E⟩ := all t t0 tT
  refine ⟨fun k hk => (A k hk).trans (pow_le_pow_left₀ (by positivity) y2 2), fun k hk => (C k hk).trans (pow_le_pow_left₀ (by positivity) z2 2), fun B => (D B).trans ?_, fun μ hμ => (E μ hμ).trans (pow_le_pow_left₀ (by positivity) ?_ 2)⟩
  · rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right (b1.trans ?_) (norm_nonneg _)
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) m0.le
  · calc _ ≤ t * (2 * G * (2 / m + 2 / m)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add y2 z2) (by positivity)) t0
      _ = 8 * G * t / m := by ring

end light

section limit
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The hand used `l` times takes `l` quanta out of the wave. -/
theorem hand_pow (k : κ) (l : ℕ) (x : Field κ W) (n : κ →₀ ℕ) : (hand k ^ l) x n = x (n + Finsupp.single k l) := by
  induction l generalizing n with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, hand_at, ih, add_assoc, ← Finsupp.single_add, add_comm 1 l]

/-- **Time from a wave with finitely many quanta is never exact.** Let the wave `k` have at most `N` quanta in the state `x`. Then its hand points at no number `w` better than up to `1 / (N + 1)`. The reason: after `N + 1` steps of the hand nothing is left of the state. -/
theorem never_exact {k : κ} {N : ℕ} {x : Field κ W} (few : ∀ n : κ →₀ ℕ, N < n k → x n = 0) {w : ℂ} (hw : ‖w‖ = 1) : ‖x‖ / (N + 1) ≤ ‖hand k x - w • x‖ := by
  have gone : (hand k ^ (N + 1)) x = 0 := same fun n => by
    have z : x (n + Finsupp.single k (N + 1)) = 0 := few _ (by rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega)
    exact (hand_pow k (N + 1) x n).trans (z.trans (Truecounts.at_zero n).symm)
  have e := Within.steps (hand k) w x (N + 1)
  rw [gone, zero_sub] at e
  have a : ‖x‖ = ‖∑ j ∈ Finset.range (N + 1), w ^ (N + 1 - 1 - j) • (hand k ^ j) (hand k x - w • x)‖ := by
    rw [← e, norm_neg, norm_smul, norm_pow, hw, one_pow, one_mul]
  have b : ‖x‖ ≤ (N + 1) * ‖hand k x - w • x‖ := by
    rw [a]
    refine (norm_sum_le_of_le _ fun j _ => (?_ : _ ≤ ‖hand k x - w • x‖)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl)
    rw [norm_smul, norm_pow, hw, one_pow, one_mul]
    exact Foretold.pow_small (Truecounts.hand_small k) j _
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact b

/-- The same for all histories of a mixture together, in the mean square. The directions `w j` can be chosen freely. -/
theorem never_exact_all {J : Type*} [Fintype J] {k : κ} {N : ℕ} {χ : J → Field κ W} (few : ∀ j, ∀ n : κ →₀ ℕ, N < n k → χ j n = 0) {w : J → ℂ} (hw : ∀ j, ‖w j‖ = 1) (one : ∑ j, ‖χ j‖ ^ 2 = 1) : (1 / ((N : ℝ) + 1)) ^ 2 ≤ ∑ j, ‖hand k (χ j) - w j • χ j‖ ^ 2 := by
  calc (1 / ((N : ℝ) + 1)) ^ 2 = ∑ j, (‖χ j‖ / (N + 1)) ^ 2 := by simp only [div_pow, ← Finset.sum_div, one, one_pow]
    _ ≤ _ := Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) (never_exact (few j) (hw j)) 2

end limit

#print axioms arc_far
#print axioms arc_sq
#print axioms arc_sum
#print axioms sin_near
#print axioms cos_near
#print axioms arc_near
#print axioms arc_step
#print axioms arc_row
#print axioms view_unity
#print axioms view_step
#print axioms view_win
#print axioms soft_light
#print axioms sizes
#print axioms enough
#print axioms hand_pow
#print axioms never_exact
#print axioms never_exact_all
end Fewquanta
