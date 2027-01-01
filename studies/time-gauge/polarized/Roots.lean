import Held

/- **Many turning waves far away.** The numbers that belong to a row have simple limits, if the number of waves and their distances grow together. The limits are square roots of the distances of the two ends of the row. -/
namespace Roots
open Swaps Mirror Weave Entries Reorder Relations Conjugate Circular Evenly Glide Words Spin Pulled Held
open Filter Topology
open scoped ComplexConjugate InnerProductSpace

/-- The square root. -/
noncomputable def root (w : ℂ) : ℂ := Complex.exp (Complex.log w / 2)

theorem root_ne (w : ℂ) : root w ≠ 0 := Complex.exp_ne_zero _

theorem root_sq {w : ℂ} (h : w ≠ 0) : root w * root w = w := by
  rw [root, ← Complex.exp_add, add_halves, Complex.exp_log h]

theorem root_mul {c : ℝ} (hc : 0 < c) {w : ℂ} (h : w ≠ 0) : root (c * w) = root c * root w := by
  rw [root, root, root, Complex.log_ofReal_mul hc h, ← Complex.ofReal_log hc.le, ← Complex.exp_add]
  congr 1
  ring

theorem root_continuous {w : ℂ} (h : 0 < w.re) : ContinuousAt root w :=
  Complex.continuous_exp.continuousAt.comp ((continuousAt_clog (Or.inl h)).div_const 2)

theorem root_norm (w : ℂ) (h : w ≠ 0) : ‖root w‖ ^ 2 = ‖w‖ := by
  rw [pow_two, ← norm_mul, root_sq h]

theorem ne_of_re {w : ℂ} (h : 0 < w.re) : w ≠ 0 := fun e => by rw [e, Complex.zero_re] at h; exact lt_irrefl _ h

/-- The quotient of two roots points to the right. -/
theorem root_div {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) : (root p / root q) ^ 2 = p / q ∧ 0 < (root p / root q).re := by
  refine ⟨by rw [div_pow, pow_two, pow_two, root_sq (ne_of_re hp), root_sq (ne_of_re hq)], ?_⟩
  rw [root, root, ← Complex.exp_sub, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
  have h2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq))
  have e : (Complex.log p / 2 - Complex.log q / 2).im = (p.arg - q.arg) / 2 := by
    rw [← sub_div, show ((2 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.sub_im, Complex.log_im, Complex.log_im]
  rw [e]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A number to the right whose square is close to one is close to one. -/
theorem close_one {u : ℂ} (h : 0 ≤ u.re) : ‖u - 1‖ ≤ ‖u ^ 2 - 1‖ := by
  have : 1 ≤ ‖u + 1‖ := le_trans (by rw [Complex.add_re, Complex.one_re]; linarith) (Complex.re_le_norm (u + 1))
  rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) this

/-- What one step differs from the quotient of the roots. -/
noncomputable def rest1 (s : ℂ) : ℂ := s / (root (s - 1) * root (s + 1))

theorem two_near {u v : ℂ} {x y : ℝ} (hu : ‖u - 1‖ ≤ x) (hv : ‖v - 1‖ ≤ y) : ‖u * v - 1‖ ≤ (1 + x) * (1 + y) - 1 := by
  rw [show u * v - 1 = (u - 1) * (v - 1) + (u - 1) + (v - 1) by ring]
  have p := mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)
  have := norm_add_le ((u - 1) * (v - 1) + (u - 1)) (v - 1)
  have := norm_add_le ((u - 1) * (v - 1)) (u - 1)
  rw [norm_mul] at this
  nlinarith

theorem rest1_near {s : ℂ} {r : ℝ} (hr : 4 ≤ r) (hs : r + 1 ≤ s.re) : ‖rest1 s - 1‖ ≤ 1 / r ^ 2 := by
  have r0 : 0 < r := by linarith
  have p0 : 0 < s.re := by linarith
  have p1 : r ≤ (s - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have p2 : r ≤ (s + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have q1 : 0 < (s - 1).re := by linarith
  have q2 : 0 < (s + 1).re := by linarith
  have n1 := p1.trans (Complex.re_le_norm (s - 1))
  have n2 := p2.trans (Complex.re_le_norm (s + 1))
  have z1 := ne_of_re q1
  have z2 := ne_of_re q2
  obtain ⟨a1, b1⟩ := root_div p0 q1
  obtain ⟨a2, b2⟩ := root_div p0 q2
  have e : rest1 s = root s / root (s - 1) * (root s / root (s + 1)) := by
    rw [rest1, div_mul_div_comm, root_sq (ne_of_re p0)]
  have k1 : ‖root s / root (s - 1) - 1‖ ≤ 1 / 4 := by
    refine (close_one b1.le).trans ?_
    rw [a1, show s / (s - 1) - 1 = 1 / (s - 1) by field_simp; ring, norm_div, norm_one]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have k2 : ‖root s / root (s + 1) - 1‖ ≤ 1 / 4 := by
    refine (close_one b2.le).trans ?_
    rw [a2, show s / (s + 1) - 1 = -(1 / (s + 1)) by field_simp; ring, norm_neg, norm_div, norm_one]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have k := two_near k1 k2
  rw [← e] at k
  have re : 0 ≤ (rest1 s).re := by
    have := (Complex.abs_re_le_norm (rest1 s - 1)).trans k
    rw [Complex.sub_re, Complex.one_re] at this
    linarith [(abs_le.mp this).1]
  refine (close_one re).trans ?_
  have sq : rest1 s ^ 2 - 1 = 1 / ((s - 1) * (s + 1)) := by
    rw [rest1, div_pow, mul_pow, pow_two (root (s - 1)), pow_two (root (s + 1)), root_sq z1, root_sq z2]
    field_simp
    ring
  rw [sq, norm_div, norm_one, norm_mul, pow_two]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul n1 n2 r0.le (by linarith))

/-- **The numbers of the row in terms of square roots.** -/
theorem forms {a : Right} {y : ℂ} {r : ℝ} (hr : 4 ≤ r) (h : r + 1 ≤ y.re + a.1.re) (N : ℕ) : ∃ P : ℂ, ‖P - 1‖ ≤ (1 + 1 / r ^ 2) ^ N - 1
    ∧ gain a y N = root (y + (spot a N).1 - 1) / root (y + a.1 - 1) * P ∧ loss a y N = root (y + a.1 - 1) / root (y + (spot a N).1 - 1) * P := by
  induction N with
  | zero =>
    have e : (spot a 0).1 = a.1 := by simp [spot]
    refine ⟨1, by simp, ?_, ?_⟩ <;> rw [e, div_self (root_ne _), mul_one] <;> rfl
  | succ N ih =>
    obtain ⟨P, h1, h2, h3⟩ := ih
    set s := y + (spot a N).1 with hs
    have hsr : r + 1 ≤ s.re := by rw [hs, Complex.add_re, spot_re]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have z1 : s - 1 ≠ 0 := ne_of_re (by rw [Complex.sub_re, Complex.one_re]; linarith)
    have z2 : s + 1 ≠ 0 := ne_of_re (by rw [Complex.add_re, Complex.one_re]; linarith)
    have e : y + (spot a (N + 1)).1 - 1 = s + 1 := by rw [spot_next, hs]; ring
    refine ⟨rest1 s * P, ?_, ?_, ?_⟩
    · refine (two_near (rest1_near hr hsr) h1).trans (le_of_eq ?_)
      rw [pow_succ]
      ring
    · rw [gain, h2, e, ← hs, rest1]
      have := root_ne (s + 1)
      have := root_ne (s - 1)
      have := root_ne (y + a.1 - 1)
      have q := root_sq z1
      field_simp
      rw [pow_two, q]
    · rw [loss, h3, e, ← hs, rest1]
      have := root_ne (s + 1)
      have := root_ne (s - 1)
      have q := root_sq z2
      field_simp
      rw [pow_two, q]
      field_simp

section limits
variable {α : Type*} {l : Filter α} {C : α → ℝ}

/-- The quotient of the roots of two numbers that grow together. -/
theorem root_limit (hC : Tendsto C l atTop) {p q : α → ℂ} {p0 q0 : ℂ} (hp : Tendsto (fun i => p i / C i) l (𝓝 p0)) (hq : Tendsto (fun i => q i / C i) l (𝓝 q0)) (p1 : 0 < p0.re) (q1 : 0 < q0.re) :
    Tendsto (fun i => root (p i) / root (q i)) l (𝓝 (root p0 / root q0)) := by
  refine (((root_continuous p1).tendsto.comp hp).div ((root_continuous q1).tendsto.comp hq) (root_ne _)).congr' ?_
  filter_upwards [hC.eventually (eventually_gt_atTop 0), hp.eventually (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds p1), hq.eventually (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds q1)] with i c0 a b
  have cz : (C i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c0.ne'
  have e : ∀ x : ℂ, x = C i * (x / C i) := fun x => by field_simp
  show root (p i / C i) / root (q i / C i) = _
  conv_rhs => rw [e (p i), e (q i), root_mul c0 (ne_of_re a), root_mul c0 (ne_of_re b)]
  rw [mul_div_mul_left _ _ (root_ne _)]

variable {a : α → Right} {y : α → ℂ} {n : α → ℕ} {A ν : ℝ} {w : ℂ}

theorem small_shift (hC : Tendsto C l atTop) (k : ℂ) : Tendsto (fun i => k / (C i : ℂ)) l (𝓝 0) := by
  have : Tendsto (fun i => (((C i)⁻¹ : ℝ) : ℂ)) l (𝓝 ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hC)
  simpa [div_eq_mul_inv] using this.const_mul k

/-- **The limits of the two numbers.** -/
theorem number_limits (hC : Tendsto C l atTop) (ha : Tendsto (fun i => (a i).1 / C i) l (𝓝 (A : ℂ))) (hy : Tendsto (fun i => y i / C i) l (𝓝 w)) (hn : Tendsto (fun i => (n i : ℝ) / C i) l (𝓝 ν)) (A0 : 0 < A) (w0 : 0 ≤ w.re) (ν0 : 0 ≤ ν) :
    Tendsto (fun i => gain (a i) (y i) (n i)) l (𝓝 (root (w + A + 2 * ν) / root (w + A))) ∧ Tendsto (fun i => loss (a i) (y i) (n i)) l (𝓝 (root (w + A) / root (w + A + 2 * ν))) := by
  have hn' : Tendsto (fun i => (n i : ℂ) / C i) l (𝓝 (ν : ℂ)) := by
    refine ((Complex.continuous_ofReal.tendsto ν).comp hn).congr fun i => ?_
    show (((n i : ℝ) / C i : ℝ) : ℂ) = _
    push_cast
    rfl
  have q : Tendsto (fun i => (y i + (a i).1 - 1) / C i) l (𝓝 (w + A)) := by
    have := (hy.add ha).sub (small_shift hC 1)
    rw [sub_zero] at this
    exact this.congr fun i => by ring
  have p : Tendsto (fun i => (y i + (spot (a i) (n i)).1 - 1) / C i) l (𝓝 (w + A + 2 * ν)) := by
    refine (q.add (hn'.const_mul 2)).congr fun i => ?_
    simp only [spot]
    ring
  have q1 : 0 < (w + A).re := by rw [Complex.add_re, Complex.ofReal_re]; linarith
  have p1 : 0 < (w + A + 2 * ν).re := by
    rw [Complex.add_re, show ((2 : ℂ) * ν) = ((2 * ν : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    linarith
  -- the real part of the nearest point
  let r : α → ℝ := fun i => (y i).re + (a i).1.re - 1
  have hr : Tendsto (fun i => r i / C i) l (𝓝 (w + A).re) := by
    refine ((Complex.continuous_re.tendsto _).comp q).congr fun i => ?_
    show ((y i + (a i).1 - 1) / C i).re = _
    rw [Complex.div_ofReal_re, Complex.sub_re, Complex.add_re, Complex.one_re]
  have big : ∀ᶠ i in l, 4 ≤ r i := by
    have : Tendsto r l atTop := by
      refine (hr.pos_mul_atTop q1 hC).congr' ?_
      filter_upwards [hC.eventually (eventually_gt_atTop 0)] with i c0
      field_simp
    exact this.eventually (eventually_ge_atTop 4)
  -- the rests go to one
  have total : Tendsto (fun i => (n i : ℝ) * (1 / r i ^ 2)) l (𝓝 0) := by
    have := ((hn.mul ((tendsto_inv_atTop_zero.comp hC))).mul (hr.pow 2 |>.inv₀ (pow_ne_zero 2 q1.ne')))
    rw [mul_zero, zero_mul] at this
    refine this.congr' ?_
    filter_upwards [hC.eventually (eventually_gt_atTop 0), big] with i c0 hb
    show (n i : ℝ) / C i * (C i)⁻¹ * ((r i / C i) ^ 2)⁻¹ = _
    have : r i ≠ 0 := by linarith
    field_simp
  have cap : Tendsto (fun i => Real.exp ((n i : ℝ) * (1 / r i ^ 2)) - 1) l (𝓝 0) := by
    have := ((Real.continuous_exp.tendsto 0).comp total).sub_const 1
    rwa [Real.exp_zero, sub_self] at this
  have F : ∀ i, ∃ P : ℂ, 4 ≤ r i → ‖P - 1‖ ≤ Real.exp ((n i : ℝ) * (1 / r i ^ 2)) - 1 ∧ gain (a i) (y i) (n i) = root (y i + (spot (a i) (n i)).1 - 1) / root (y i + (a i).1 - 1) * P
      ∧ loss (a i) (y i) (n i) = root (y i + (a i).1 - 1) / root (y i + (spot (a i) (n i)).1 - 1) * P := fun i => by
    by_cases h : 4 ≤ r i
    · obtain ⟨P, h1, h2, h3⟩ := forms (a := a i) (y := y i) h (by simp only [r]; linarith) (n i)
      refine ⟨P, fun _ => ⟨h1.trans (sub_le_sub_right ?_ 1), h2, h3⟩⟩
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / r i ^ 2)]) _
    · exact ⟨1, fun h' => absurd h' h⟩
  choose P hP using F
  have P1 : Tendsto P l (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ cap)
    filter_upwards [big] with i hb
    exact (hP i hb).1
  have g := (root_limit hC p q p1 q1).mul P1
  have l' := (root_limit hC q p q1 p1).mul P1
  rw [mul_one] at g l'
  refine ⟨g.congr' ?_, l'.congr' ?_⟩
  · filter_upwards [big] with i hb
    exact (hP i hb).2.1.symm
  · filter_upwards [big] with i hb
    exact (hP i hb).2.2.symm

end limits

#print axioms root_ne
#print axioms root_sq
#print axioms root_mul
#print axioms root_continuous
#print axioms root_norm
#print axioms ne_of_re
#print axioms root_div
#print axioms close_one
#print axioms two_near
#print axioms rest1_near
#print axioms forms
#print axioms root_limit
#print axioms small_shift
#print axioms number_limits
end Roots
