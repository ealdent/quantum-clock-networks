import Escort

/- **Waves and heavy clocks on finitely many rings.** The space between the axis and a mirror is cut into `n` rings of the same width `d`. The ring `i` has the distance `(i + 1/2) d` from the axis. The wave on it has the height `ψ i` and the speed `p i`, and at the mirror the height is zero. The clocks on the ring have the energy `m i` for each unit of length. The rate of a clock on a ring depends on the energy of all waves from there on outwards, and on the height of the wave at the ring. The file has the total energy, and computes from it the law of motion: light moves slower outside a heavy clock, and there the waves move slower too. -/
namespace Rings
open Finset Filter Topology Escort

variable (d : ℝ) (n : ℕ) (m : ℕ → ℝ)

/-- The weight of the ring `j`: its distance times its width. -/
noncomputable def wt (j : ℕ) : ℝ := (j + 1 / 2) * d ^ 2

/-- The energy of the waves on the ring `j` and on the way to the next one. -/
noncomputable def swing (ψ p : ℕ → ℝ) (j : ℕ) : ℝ := wt d j * p j ^ 2 + (j + 1) * (ψ (j + 1) - ψ j) ^ 2

/-- The energy of the waves from the ring `i` on. -/
noncomputable def above (ψ p : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Ico i n, swing d ψ p j

/-- **The rate of a clock on the ring `i`**, in the time at the mirror. -/
noncomputable def slow (ψ p : ℕ → ℝ) (i : ℕ) : ℝ := Real.exp (-above d n ψ p i - ψ i)

/-- **The speed of light inside the ring `j`.** It starts with the rate on the axis and falls at each ring by the energy of the clocks times their rate. -/
noncomputable def speed (ψ p : ℕ → ℝ) (j : ℕ) : ℝ := Real.exp (-above d n ψ p 0) - ∑ i ∈ range j, m i * slow d n ψ p i

/-- The pull between the rings `j - 1` and `j`. -/
noncomputable def flux (ψ p : ℕ → ℝ) (j : ℕ) : ℝ := j * speed d n m ψ p j * (ψ j - ψ (j - 1))

/-- How fast the height changes. -/
noncomputable def rise (ψ p : ℕ → ℝ) (j : ℕ) : ℝ := speed d n m ψ p (j + 1) * p j

/-- How fast the speed changes, times the weight of the ring. The clocks on the ring push the wave. -/
noncomputable def push (ψ p : ℕ → ℝ) (j : ℕ) : ℝ := flux d n m ψ p (j + 1) - flux d n m ψ p j + m j * slow d n ψ p j / 2

/-- **The total energy.** It is the opposite of the speed of light at the mirror. -/
noncomputable def cost (ψ p : ℕ → ℝ) : ℝ := -speed d n m ψ p n

/-- The sum by parts: `c` is zero at the axis and `ξ` is zero at the mirror. -/
theorem by_parts (c ξ : ℕ → ℝ) (c0 : c 0 = 0) (n : ℕ) : ∑ j ∈ range n, c (j + 1) * (ξ (j + 1) - ξ j) = c n * ξ n - ∑ j ∈ range n, (c (j + 1) - c j) * ξ j := by
  induction n with
  | zero => simp [c0]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    ring

/-- The change of the energy of the waves on one ring. -/
noncomputable def bend (ψ p ξ η : ℕ → ℝ) (j : ℕ) : ℝ := 2 * wt d j * p j * η j + 2 * (j + 1) * (ψ (j + 1) - ψ j) * (ξ (j + 1) - ξ j)

theorem swing_moves (ψ p ξ η : ℕ → ℝ) (j : ℕ) : HasDerivAt (fun h : ℝ => swing d (ψ + h • ξ) (p + h • η) j) (bend d ψ p ξ η j) 0 := by
  have a : HasDerivAt (fun h : ℝ => p j + h * η j) (η j) 0 := (((hasDerivAt_id (0 : ℝ)).mul_const (η j)).const_add _).congr_deriv (one_mul _)
  have b : HasDerivAt (fun h : ℝ => (ψ (j + 1) + h * ξ (j + 1)) - (ψ j + h * ξ j)) (ξ (j + 1) - ξ j) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul_const (ξ (j + 1))).const_add _).fun_sub (((hasDerivAt_id (0 : ℝ)).mul_const (ξ j)).const_add _)).congr_deriv (by ring)
  refine (((a.fun_pow 2).const_mul (wt d j)).fun_add ((b.fun_pow 2).const_mul ((j : ℝ) + 1))).congr_deriv ?_
  rw [bend]
  push_cast
  ring

theorem above_moves (ψ p ξ η : ℕ → ℝ) (i : ℕ) : HasDerivAt (fun h : ℝ => above d n (ψ + h • ξ) (p + h • η) i) (∑ j ∈ Ico i n, bend d ψ p ξ η j) 0 := HasDerivAt.fun_sum fun j _ => swing_moves d ψ p ξ η j

theorem slow_moves (ψ p ξ η : ℕ → ℝ) (i : ℕ) : HasDerivAt (fun h : ℝ => slow d n (ψ + h • ξ) (p + h • η) i) (slow d n ψ p i * (-(∑ j ∈ Ico i n, bend d ψ p ξ η j) - ξ i)) 0 := by
  have b : HasDerivAt (fun h : ℝ => ψ i + h * ξ i) (ξ i) 0 := (((hasDerivAt_id (0 : ℝ)).mul_const (ξ i)).const_add _).congr_deriv (one_mul _)
  have e := ((above_moves d n ψ p ξ η i).fun_neg.fun_sub b).exp
  refine e.congr_deriv ?_
  simp [slow]

/-- **The law of motion follows from the total energy.** -/
theorem cost_moves (ψ p ξ η : ℕ → ℝ) (ξn : ξ n = 0) :
    HasDerivAt (fun h : ℝ => cost d n m (ψ + h • ξ) (p + h • η)) (∑ j ∈ range n, -(2 * push d n m ψ p j) * ξ j + ∑ j ∈ range n, 2 * wt d j * rise d n m ψ p j * η j) 0 := by
  have a := (above_moves d n ψ p ξ η 0).fun_neg.exp
  have b := HasDerivAt.fun_sum (u := range n) fun i _ => (slow_moves d n ψ p ξ η i).const_mul (m i)
  refine (a.fun_sub b).fun_neg.congr_deriv ?_
  simp only [zero_smul, add_zero]
  set E := Real.exp (-above d n ψ p 0) with hE
  have swap : ∑ i ∈ range n, m i * (slow d n ψ p i * ∑ j ∈ Ico i n, bend d ψ p ξ η j) = ∑ j ∈ range n, (∑ i ∈ range (j + 1), m i * slow d n ψ p i) * bend d ψ p ξ η j := by
    simp only [mul_sum, sum_mul, range_eq_Ico]
    rw [sum_Ico_Ico_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have e1 : ∑ j ∈ range n, speed d n m ψ p (j + 1) * bend d ψ p ξ η j = E * ∑ j ∈ range n, bend d ψ p ξ η j - ∑ i ∈ range n, m i * (slow d n ψ p i * ∑ j ∈ Ico i n, bend d ψ p ξ η j) := by
    rw [swap, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [speed, ← hE]; ring
  have e2 : ∑ j ∈ range n, speed d n m ψ p (j + 1) * bend d ψ p ξ η j = ∑ j ∈ range n, 2 * wt d j * rise d n m ψ p j * η j + 2 * ∑ j ∈ range n, flux d n m ψ p (j + 1) * (ξ (j + 1) - ξ j) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [bend, rise, flux, Nat.add_sub_cancel]
    push_cast
    ring
  rw [by_parts _ ξ (by simp [flux]) n, ξn, mul_zero, zero_sub] at e2
  have e3 : ∑ j ∈ range n, -(2 * push d n m ψ p j) * ξ j = 2 * -(∑ j ∈ range n, (flux d n m ψ p (j + 1) - flux d n m ψ p j) * ξ j) - ∑ i ∈ range n, m i * (slow d n ψ p i * ξ i) := by
    rw [mul_neg, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [push]; ring
  have e4 : ∑ i ∈ range n, m i * (slow d n ψ p i * (-(∑ j ∈ Ico i n, bend d ψ p ξ η j) - ξ i)) = -(∑ i ∈ range n, m i * (slow d n ψ p i * ∑ j ∈ Ico i n, bend d ψ p ξ η j)) - ∑ i ∈ range n, m i * (slow d n ψ p i * ξ i) := by
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e3, e4, Nat.Ico_zero_eq_range]
  linarith

/-! ### Everything stays bounded -/

variable {d n m}

theorem wt_pos (d0 : 0 < d) (j : ℕ) : 0 < wt d j := by unfold wt; positivity

theorem swing_pos (d0 : 0 < d) (ψ p : ℕ → ℝ) (j : ℕ) : 0 ≤ swing d ψ p j := by have := wt_pos d0 j; unfold swing; positivity

theorem slow_pos (ψ p : ℕ → ℝ) (i : ℕ) : 0 < slow d n ψ p i := Real.exp_pos _

theorem above_pos (d0 : 0 < d) (ψ p : ℕ → ℝ) (i : ℕ) : 0 ≤ above d n ψ p i := sum_nonneg fun j _ => swing_pos d0 ψ p j

/-- A wave that is deep at the ring `i` has much energy outside of it. -/
theorem deep (d0 : 0 < d) {ψ p : ℕ → ℝ} (ψn : ψ n = 0) {i : ℕ} (hi : i ≤ n) {c : ℝ} (c0 : 0 < c) : -ψ i ≤ c * above d n ψ p i + (∑ j ∈ Ico i n, ((j : ℝ) + 1)⁻¹) / (4 * c) := by
  have t : ∑ j ∈ Ico i n, (ψ (j + 1) - ψ j) = -ψ i := by rw [sum_Ico_sub ψ hi, ψn, zero_sub]
  rw [← t, above, mul_sum, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have a : 0 ≤ wt d j * p j ^ 2 := mul_nonneg (wt_pos d0 j).le (sq_nonneg _)
  have b : (0 : ℝ) < j + 1 := by positivity
  have k : ψ (j + 1) - ψ j ≤ c * ((j + 1) * (ψ (j + 1) - ψ j) ^ 2) + ((j : ℝ) + 1)⁻¹ / (4 * c) := by
    have h := sq_nonneg (2 * c * (j + 1) * (ψ (j + 1) - ψ j) - 1)
    have e : c * ((j + 1) * (ψ (j + 1) - ψ j) ^ 2) + ((j : ℝ) + 1)⁻¹ / (4 * c) - (ψ (j + 1) - ψ j) = (2 * c * (j + 1) * (ψ (j + 1) - ψ j) - 1) ^ 2 / (4 * c * (j + 1)) := by field_simp; ring
    have := div_nonneg h (by positivity : (0 : ℝ) ≤ 4 * c * (j + 1))
    linarith
  rw [swing, mul_add]
  have := mul_nonneg c0.le a
  linarith

theorem small (c : ℝ) (c0 : 0 < c) (x : ℝ) : |x| * Real.exp (-(c * x ^ 2)) ≤ 1 + 1 / c := by
  have e := Real.add_one_le_exp (c * x ^ 2)
  have ep := Real.exp_pos (c * x ^ 2)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ ep]
  have h : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
  have h2 : 1 + x ^ 2 ≤ (1 + 1 / c) * (c * x ^ 2 + 1) := by
    have : (1 + 1 / c) * (c * x ^ 2 + 1) = 1 + x ^ 2 + (c * x ^ 2 + 1 / c) := by field_simp; ring
    rw [this]
    have : 0 ≤ c * x ^ 2 + 1 / c := by positivity
    linarith
  exact h.trans (h2.trans (mul_le_mul_of_nonneg_left e (by positivity)))

/-- The rate times the size of any wave outside of the clock is bounded. -/
theorem slow_tame (d0 : 0 < d) (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ ψ p : ℕ → ℝ, ψ n = 0 → ∀ i, i ≤ n → slow d n ψ p i ≤ C ∧ ∀ j, i ≤ j → j < n → slow d n ψ p i * |p j| ≤ C ∧ slow d n ψ p i * |ψ (j + 1) - ψ j| ≤ C := by
  let c : ℝ := d ^ 2 / 4
  have c0 : 0 < c := by positivity
  let H : ℝ := ∑ j ∈ range n, ((j : ℝ) + 1)⁻¹
  let C := Real.exp (H / 2) * (1 + 1 / c) + Real.exp (H / 2) * (1 + 1 / (1 / 2)) + Real.exp (H / 2)
  have C0 : 0 ≤ C := by positivity
  refine ⟨C, C0, fun ψ p ψn i hi => ?_⟩
  have H1 : ∑ j ∈ Ico i n, ((j : ℝ) + 1)⁻¹ ≤ H := sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) fun _ _ _ => by positivity
  have D := deep d0 ψn hi (p := p) (c := 1 / 2) (by norm_num)
  have a0 := above_pos (n := n) d0 ψ p i
  have s : slow d n ψ p i ≤ Real.exp (H / 2) * Real.exp (-(above d n ψ p i / 2)) := by
    rw [slow, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : (∑ j ∈ Ico i n, ((j : ℝ) + 1)⁻¹) / (4 * (1 / 2)) ≤ H / 2 := by linarith
    linarith
  have s1 : slow d n ψ p i ≤ Real.exp (H / 2) := s.trans (mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)))
  refine ⟨s1.trans (le_add_of_nonneg_left (by positivity)), fun j ij jn => ?_⟩
  have big : swing d ψ p j ≤ above d n ψ p i := single_le_sum (f := swing d ψ p) (fun j _ => swing_pos d0 ψ p j) (mem_Ico.mpr ⟨ij, jn⟩)
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have g1 : c * p j ^ 2 ≤ above d n ψ p i / 2 := by
    have : d ^ 2 / 2 * p j ^ 2 ≤ wt d j * p j ^ 2 := mul_le_mul_of_nonneg_right (by unfold wt; nlinarith [mul_nonneg j0 (sq_nonneg d)]) (sq_nonneg _)
    have h2 : 0 ≤ ((j : ℝ) + 1) * (ψ (j + 1) - ψ j) ^ 2 := by positivity
    rw [swing] at big
    show d ^ 2 / 4 * p j ^ 2 ≤ _
    linarith
  have g2 : 1 / 2 * (ψ (j + 1) - ψ j) ^ 2 ≤ above d n ψ p i / 2 := by
    have : (ψ (j + 1) - ψ j) ^ 2 ≤ ((j : ℝ) + 1) * (ψ (j + 1) - ψ j) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ wt d j * p j ^ 2 := mul_nonneg (wt_pos d0 j).le (sq_nonneg _)
    rw [swing] at big
    linarith
  have go : ∀ (x e : ℝ), 0 < e → e * x ^ 2 ≤ above d n ψ p i / 2 → slow d n ψ p i * |x| ≤ Real.exp (H / 2) * (1 + 1 / e) := fun x e e0 h => by
    calc slow d n ψ p i * |x| ≤ Real.exp (H / 2) * Real.exp (-(e * x ^ 2)) * |x| := mul_le_mul_of_nonneg_right (s.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le)) (abs_nonneg _)
      _ = Real.exp (H / 2) * (|x| * Real.exp (-(e * x ^ 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (small e e0 x) (Real.exp_pos _).le
  have p1 : 0 ≤ Real.exp (H / 2) * (1 + 1 / c) := by positivity
  have p2 : 0 ≤ Real.exp (H / 2) * (1 + 1 / (1 / 2)) := by positivity
  have p3 := (Real.exp_pos (H / 2)).le
  exact ⟨(go _ c c0 g1).trans (by simp only [C]; linarith), (go _ (1 / 2) (by norm_num) g2).trans (by simp only [C]; linarith)⟩

theorem axis_tame (d0 : 0 < d) (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ ψ p : ℕ → ℝ, ∀ j, j < n → Real.exp (-above d n ψ p 0) * |p j| ≤ C ∧ Real.exp (-above d n ψ p 0) * |ψ (j + 1) - ψ j| ≤ C := by
  let c : ℝ := d ^ 2 / 2
  have c0 : 0 < c := by positivity
  refine ⟨(1 + 1 / c) + (1 + 1 / 1), by positivity, fun ψ p j jn => ?_⟩
  have big : swing d ψ p j ≤ above d n ψ p 0 := single_le_sum (f := swing d ψ p) (fun j _ => swing_pos d0 ψ p j) (mem_Ico.mpr ⟨Nat.zero_le j, jn⟩)
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [swing] at big
  have h1 : c * p j ^ 2 ≤ wt d j * p j ^ 2 := mul_le_mul_of_nonneg_right (by show d ^ 2 / 2 ≤ (j + 1 / 2) * d ^ 2; nlinarith [mul_nonneg j0 (sq_nonneg d)]) (sq_nonneg _)
  have h2 : 1 * (ψ (j + 1) - ψ j) ^ 2 ≤ ((j : ℝ) + 1) * (ψ (j + 1) - ψ j) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ c * p j ^ 2 := by positivity
  have h4 := sq_nonneg (ψ (j + 1) - ψ j)
  have go : ∀ (x e : ℝ), 0 < e → e * x ^ 2 ≤ above d n ψ p 0 → Real.exp (-above d n ψ p 0) * |x| ≤ 1 + 1 / e := fun x e e0 h => by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h)) (abs_nonneg _)).trans (small e e0 x)
  have q1 : 0 ≤ 1 + 1 / c := by positivity
  have k1 : c * p j ^ 2 ≤ above d n ψ p 0 := by linarith
  have k2 : 1 * (ψ (j + 1) - ψ j) ^ 2 ≤ above d n ψ p 0 := by linarith
  exact ⟨(go _ c c0 k1).trans (le_add_of_nonneg_right (by norm_num)), (go _ 1 one_pos k2).trans (le_add_of_nonneg_left q1)⟩

/-! ### The same on the finite set of rings -/

/-- Heights on the `n` rings, with zero at the mirror and outside of it. -/
noncomputable def ext (x : Fin n → ℝ) (j : ℕ) : ℝ := if h : j < n then x ⟨j, h⟩ else 0

theorem ext_in (x : Fin n → ℝ) (i : Fin n) : ext x i = x i := by simp [ext]

theorem ext_out (x : Fin n → ℝ) {j : ℕ} (h : n ≤ j) : ext x j = 0 := by simp [ext, not_lt.mpr h]

theorem ext_flows (j : ℕ) : Continuous fun x : Fin n → ℝ => ext x j := by
  unfold ext
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem ext_line (x y : Fin n → ℝ) (h : ℝ) : ext (x + h • y) = ext x + h • ext y := funext fun j => by
  show ext (x + h • y) j = ext x j + h * ext y j
  unfold ext
  split_ifs
  · rfl
  · ring

theorem above_flows (i : ℕ) : Continuous fun x : (Fin n → ℝ) × (Fin n → ℝ) => above d n (ext x.1) (ext x.2) i := by
  have a : ∀ j, Continuous fun x : (Fin n → ℝ) × (Fin n → ℝ) => ext x.1 j := fun j => (ext_flows j).comp continuous_fst
  have b : ∀ j, Continuous fun x : (Fin n → ℝ) × (Fin n → ℝ) => ext x.2 j := fun j => (ext_flows j).comp continuous_snd
  unfold above swing
  fun_prop

theorem slow_flows (i : ℕ) : Continuous fun x : (Fin n → ℝ) × (Fin n → ℝ) => slow d n (ext x.1) (ext x.2) i :=
  Real.continuous_exp.comp ((above_flows i).neg.sub ((ext_flows i).comp continuous_fst))

theorem speed_flows (j : ℕ) : Continuous fun x : (Fin n → ℝ) × (Fin n → ℝ) => speed d n m (ext x.1) (ext x.2) j :=
  (Real.continuous_exp.comp (above_flows 0).neg).sub (continuous_finset_sum _ fun i _ => continuous_const.mul (slow_flows i))

/-- The rate of a clock on a ring is a bounded observable. -/
theorem slow_calm (d0 : 0 < d) {i : ℕ} (hi : i ≤ n) : Calm fun ψ p : Fin n → ℝ => slow d n (ext ψ) (ext p) i := by
  obtain ⟨C, C0, h⟩ := slow_tame d0 n
  refine ⟨slow_flows i, C, fun ψ p => ?_⟩
  show |slow d n (ext ψ) (ext p) i| ≤ C
  rw [abs_of_pos (slow_pos _ _ _)]
  exact (h _ _ (ext_out ψ le_rfl) i hi).1

/-- **The rings obey Hamilton's law with a bounded energy.** -/
theorem rings_force (d0 : 0 < d) (m : ℕ → ℝ) : Force (fun ψ p : Fin n → ℝ => cost d n m (ext ψ) (ext p)) (fun ψ p i => -(2 * push d n m (ext ψ) (ext p) i)) fun ψ p i => 2 * wt d i * rise d n m (ext ψ) (ext p) i := by
  obtain ⟨C, C0, h⟩ := slow_tame d0 n
  obtain ⟨C', C'0, h'⟩ := axis_tame d0 n
  have sp : ∀ (ψ p : Fin n → ℝ) (j : ℕ), j ≤ n → |speed d n m (ext ψ) (ext p) j| ≤ 1 + ∑ i ∈ range n, |m i| * C := fun ψ p j jn => by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (above_pos d0 _ _ _))
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr jn) fun _ _ _ => by positivity))
      rw [abs_mul, abs_of_pos (slow_pos _ _ _)]
      exact mul_le_mul_of_nonneg_left (h _ _ (ext_out ψ le_rfl) i ((mem_range.mp hi).le.trans jn)).1 (abs_nonneg _)
  let D := C' + ∑ i ∈ range n, |m i| * C
  have D0 : 0 ≤ D := add_nonneg C'0 (sum_nonneg fun _ _ => by positivity)
  -- the speed of light times any wave outside
  have go : ∀ (ψ p : Fin n → ℝ) (j : ℕ) (x : ℝ), j < n → Real.exp (-above d n (ext ψ) (ext p) 0) * |x| ≤ C' → (∀ i, i ≤ j → slow d n (ext ψ) (ext p) i * |x| ≤ C) → |speed d n m (ext ψ) (ext p) (j + 1) * x| ≤ D := fun ψ p j x jn a b => by
    rw [speed, sub_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rwa [abs_mul, abs_of_pos (Real.exp_pos _)]
    · rw [sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr jn) fun _ _ _ => by positivity))
      rw [abs_mul, abs_mul, abs_of_pos (slow_pos _ _ _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (b i (Nat.lt_succ_iff.mp (mem_range.mp hi))) (abs_nonneg _)
  have g1 : ∀ (ψ p : Fin n → ℝ) (j : ℕ), j < n → |rise d n m (ext ψ) (ext p) j| ≤ D := fun ψ p j jn => go ψ p j _ jn (h' _ _ j jn).1 fun i ij => ((h _ _ (ext_out ψ le_rfl) i (ij.trans jn.le)).2 j ij jn).1
  have g2 : ∀ (ψ p : Fin n → ℝ) (j : ℕ), j < n → |flux d n m (ext ψ) (ext p) (j + 1)| ≤ (j + 1) * D := fun ψ p j jn => by
    have k := go ψ p j _ jn (h' _ _ j jn).2 fun i ij => ((h _ _ (ext_out ψ le_rfl) i (ij.trans jn.le)).2 j ij jn).2
    rw [flux, mul_assoc, Nat.add_sub_cancel, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    exact mul_le_mul_of_nonneg_left k (by positivity)
  have g3 : ∀ (ψ p : Fin n → ℝ) (j : ℕ), j < n → |flux d n m (ext ψ) (ext p) j| ≤ (j + 1) * D := fun ψ p j jn => by
    cases j with
    | zero => rw [flux, Nat.cast_zero, zero_mul, zero_mul, abs_zero]; positivity
    | succ j =>
      refine (g2 ψ p j (Nat.lt_of_succ_lt jn)).trans (mul_le_mul_of_nonneg_right ?_ D0)
      push_cast
      linarith
  have ce : ∀ j, Continuous fun x : (Fin n → ℝ) × (Fin n → ℝ) => ext x.1 j := fun j => (ext_flows j).comp continuous_fst
  have ce' : ∀ j, Continuous fun x : (Fin n → ℝ) × (Fin n → ℝ) => ext x.2 j := fun j => (ext_flows j).comp continuous_snd
  have cf : ∀ j, Continuous fun x : (Fin n → ℝ) × (Fin n → ℝ) => flux d n m (ext x.1) (ext x.2) j := fun j => (continuous_const.mul (speed_flows j)).mul ((ce j).sub (ce (j - 1)))
  refine ⟨⟨(speed_flows n).neg, _, fun ψ p => (abs_neg _).le.trans (sp ψ p n le_rfl)⟩, fun i => ⟨?_, 2 * ((i + 1) * D + (i + 1) * D + |m i| * C / 2), fun ψ p => ?_⟩, fun i => ⟨?_, 2 * wt d i * D, fun ψ p => ?_⟩, fun ψ p ξ η => ?_⟩
  · exact (continuous_const.mul (((cf _).sub (cf _)).add ((continuous_const.mul (slow_flows _)).div_const _))).neg
  · rw [abs_neg, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (g2 ψ p i i.2) (g3 ψ p i i.2))) ?_)) two_pos.le
    rw [abs_div, abs_two, abs_mul, abs_of_pos (slow_pos _ _ _)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h _ _ (ext_out ψ le_rfl) i i.2.le).1 (abs_nonneg _)) two_pos.le
  · exact continuous_const.mul ((speed_flows _).mul (ce' _))
  · have w := wt_pos d0 i
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (g1 ψ p i i.2) (by positivity)
  · have c := cost_moves d n m (ext ψ) (ext p) (ext ξ) (ext η) (ext_out ξ le_rfl)
    simp only [ext_line]
    refine c.congr_deriv (congrArg₂ _ ?_ ?_)
    · rw [← Fin.sum_univ_eq_sum_range (fun j => -(2 * push d n m (ext ψ) (ext p) j) * ext ξ j) n]
      exact sum_congr rfl fun i _ => by rw [ext_in]
    · rw [← Fin.sum_univ_eq_sum_range (fun j => 2 * wt d j * rise d n m (ext ψ) (ext p) j * ext η j) n]
      exact sum_congr rfl fun i _ => by rw [ext_in]

#print axioms by_parts
#print axioms swing_moves
#print axioms above_moves
#print axioms slow_moves
#print axioms cost_moves
#print axioms wt_pos
#print axioms swing_pos
#print axioms slow_pos
#print axioms above_pos
#print axioms deep
#print axioms small
#print axioms slow_tame
#print axioms axis_tame
#print axioms ext_in
#print axioms ext_out
#print axioms ext_flows
#print axioms ext_line
#print axioms above_flows
#print axioms slow_flows
#print axioms speed_flows
#print axioms slow_calm
#print axioms rings_force
end Rings
