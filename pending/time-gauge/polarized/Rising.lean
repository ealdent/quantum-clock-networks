import Szego

/- **The strong limit theorem.** This file finishes the proof that the determinants of the averages with the weight `|exp f|²` rise to `exp (∑ m |f m|²)`. -/
namespace Rising
open MeasureTheory Filter Topology Least Minors Pointed Szego
open scoped ComplexConjugate Real

/-- **The determinants are real and at least one.** -/
theorem climb {β : ℕ → ℂ} (h : Fast β) : ∀ n, 1 ≤ size β n ∧ (table (load β) n).det = (size β n : ℂ) := fun n => by
  induction n with
  | zero => simp [size]
  | succ n ih =>
    have ne : (table (tilt (load β) 0) n).det ≠ 0 := by
      rw [tilt_none, ih.2]
      exact_mod_cast (one_pos.trans_le ih.1).ne'
    obtain ⟨m, lo, -, e⟩ := step h (by simp) n ne
    rw [tilt_none, ih.2, ← Complex.ofReal_mul] at e
    have s : size β (n + 1) = size β n * m := by rw [size, e, Complex.ofReal_re]
    rw [lift_zero] at lo
    simp only [norm_zero, norm_one] at lo
    exact ⟨by rw [s]; nlinarith [ih.1], by rw [e, s]⟩

theorem size_pos {β : ℕ → ℂ} (h : Fast β) (n : ℕ) : 0 < size β n := one_pos.trans_le (climb h n).1

/-- One row more, for the whole sequence. -/
theorem row {β : ℕ → ℂ} (h : Fast β) {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ m : ℕ → ℝ, (∀ n, size β (n + 1) = size (β + factor a) n * m n) ∧ (∀ n, (1 - ‖a‖ ^ 2) * ‖lift β (conj a)‖ ^ 2 ≤ m n) ∧ Tendsto m atTop (𝓝 ((1 - ‖a‖ ^ 2) * ‖lift β (conj a)‖ ^ 2)) := by
  have h' := h.add (factor_fast ha)
  have hα : ‖conj a‖ < 1 := by rwa [RCLike.norm_conj]
  have t := tilt_load h ha
  have ne : ∀ n, (table (tilt (load β) (conj a)) n).det ≠ 0 := fun n => by
    rw [t, (climb h' n).2]
    exact_mod_cast (size_pos h' n).ne'
  choose m lo up e using fun n => step h hα n (ne n)
  rw [RCLike.norm_conj] at lo
  refine ⟨m, fun n => ?_, lo, ?_⟩
  · have := e n
    rw [t, (climb h' n).2, ← Complex.ofReal_mul] at this
    rw [size, this, Complex.ofReal_re]
  · refine Metric.tendsto_atTop.mpr fun ε ε0 => ?_
    obtain ⟨N, hN⟩ := point_reached hα h.lift h.lift_inv (fun z _ => Complex.exp_ne_zero _) (half_pos ε0)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨d, hd⟩ := hN n hn
    have u := (up n d).trans hd
    rw [RCLike.norm_conj] at u
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [lo n]

theorem factor_none : factor 0 = 0 := funext fun k => by simp [factor]

/-- **The determinants rise.** -/
theorem rises {β : ℕ → ℂ} (h : Fast β) : ∃ m : ℕ → ℝ, (∀ n, size β (n + 1) = size β n * m n) ∧ (∀ n, 1 ≤ m n) ∧ Tendsto m atTop (𝓝 1) := by
  obtain ⟨m, e, lo, t⟩ := row h (a := 0) (by simp)
  rw [factor_none, add_zero] at e
  simp only [map_zero, lift_zero, norm_zero, norm_one] at lo t
  norm_num at lo t
  exact ⟨m, e, lo, t⟩

theorem size_mono {β : ℕ → ℂ} (h : Fast β) : Monotone (size β) := monotone_nat_of_le_succ fun n => by
  obtain ⟨m, e, lo, -⟩ := rises h
  rw [e]
  exact le_mul_of_one_le_right (size_pos h n).le (lo n)

/-- The sum in the limit. -/
noncomputable def energy (β : ℕ → ℂ) : ℝ := ∑' k : ℕ, (k + 1) * ‖β k‖ ^ 2

theorem energy_sums {β : ℕ → ℂ} (h : Fast β) : Summable fun k : ℕ => ((k : ℝ) + 1) * ‖β k‖ ^ 2 := by
  obtain ⟨C, q, q0, q1, b⟩ := h
  have r1 : ‖q ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_lt_one₀ q0.le q1 two_ne_zero
  have s := ((summable_pow_mul_geometric_of_norm_lt_one 1 r1).add (summable_geometric_of_norm_lt_one r1)).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) s
  have sq := pow_le_pow_left₀ (norm_nonneg _) (b k) 2
  calc ((k : ℝ) + 1) * ‖β k‖ ^ 2 ≤ (k + 1) * (C * q ^ k) ^ 2 := mul_le_mul_of_nonneg_left sq (by positivity)
    _ = _ := by ring

/-- **How the sum changes with one factor more.** -/
theorem energy_factor {β : ℕ → ℂ} (h : Fast β) {a : ℂ} (ha : ‖a‖ < 1) :
    Real.exp (energy (β + factor a) - energy β) = ((1 - ‖a‖ ^ 2) * ‖lift β (conj a)‖ ^ 2)⁻¹ := by
  have a2 : ‖a‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) ha two_ne_zero
  have s1 := (energy_sums h).hasSum
  have s2 := (Complex.hasSum_re (h.sums (z := conj a) (by rw [RCLike.norm_conj]; exact ha.le)).hasSum).mul_left 2
  have s3 := Real.hasSum_pow_div_log_of_abs_lt_one (x := ‖a‖ ^ 2) (by rwa [abs_of_nonneg (by positivity)])
  have s := (s1.sub s2).add s3
  have e : energy (β + factor a) = energy β - 2 * (ser β (conj a)).re + -Real.log (1 - ‖a‖ ^ 2) := by
    refine HasSum.tsum_eq (HasSum.congr_fun s fun k => ?_)
    have c : ((k : ℝ) + 1) ≠ 0 := by positivity
    have c' : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast c
    have n : ‖β k + factor a k‖ ^ 2 = ‖β k‖ ^ 2 - 2 * (β k * conj a ^ (k + 1)).re / (k + 1) + (‖a‖ ^ 2) ^ (k + 1) / (k + 1) ^ 2 := by
      have f : factor a k = ((-(1 / ((k : ℝ) + 1)) : ℝ) : ℂ) * a ^ (k + 1) := by
        rw [factor]
        push_cast
        ring
      rw [f, Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm, norm_mul, Complex.norm_real, map_mul, Complex.conj_ofReal, map_pow, mul_pow, norm_pow, Real.norm_eq_abs, sq_abs]
      rw [show β k * (((-(1 / ((k : ℝ) + 1)) : ℝ) : ℂ) * conj a ^ (k + 1)) = ((-(1 / ((k : ℝ) + 1)) : ℝ) : ℂ) * (β k * conj a ^ (k + 1)) by ring, Complex.re_ofReal_mul]
      field_simp
      ring
    show ((k : ℝ) + 1) * ‖β k + factor a k‖ ^ 2 = _
    rw [n]
    field_simp
  rw [e, show energy β - 2 * (ser β (conj a)).re + -Real.log (1 - ‖a‖ ^ 2) - energy β = -(Real.log (1 - ‖a‖ ^ 2) + 2 * (ser β (conj a)).re) by ring, Real.exp_neg, Real.exp_add, Real.exp_log (by linarith), lift, Complex.norm_exp, ← Real.exp_nat_mul]
  push_cast
  rfl

/-- The determinants change in the limit like the sum. -/
def Moves (f : ℕ → ℂ) : Prop := Fast f ∧ ∀ β, Fast β → Tendsto (fun n => size (β + f) n / size β n) atTop (𝓝 (Real.exp (energy (β + f) - energy β)))

/-- **One factor more.** -/
theorem moves_factor {a : ℂ} (ha : ‖a‖ < 1) : Moves (factor a) := by
  refine ⟨factor_fast ha, fun β h => ?_⟩
  obtain ⟨m, e, -, t⟩ := rises h
  obtain ⟨m', e', lo', t'⟩ := row h ha
  have p : 0 < (1 - ‖a‖ ^ 2) * ‖lift β (conj a)‖ ^ 2 := mul_pos (by nlinarith [norm_nonneg a]) (pow_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)) 2)
  rw [energy_factor h ha, inv_eq_one_div]
  refine (t.div t' p.ne').congr fun n => ?_
  have q := size_pos h n
  have q' := p.trans_le (lo' n)
  show m n / m' n = _
  rw [div_eq_div_iff q'.ne' q.ne', mul_comm, ← e, e']

theorem Moves.add {f g : ℕ → ℂ} (hf : Moves f) (hg : Moves g) : Moves (f + g) := by
  refine ⟨hf.1.add hg.1, fun β h => ?_⟩
  have t := (hg.2 _ (h.add hf.1)).mul (hf.2 _ h)
  rw [← Real.exp_add, sub_add_sub_cancel, add_assoc] at t
  exact t.congr fun n => div_mul_div_cancel₀ (size_pos (h.add hf.1) n).ne'

theorem Moves.neg {f : ℕ → ℂ} (hf : Moves f) : Moves (-f) := by
  refine ⟨hf.1.neg, fun β h => ?_⟩
  have t := (hf.2 _ (h.add hf.1.neg)).inv₀ (Real.exp_pos _).ne'
  rw [← Real.exp_neg, neg_sub, neg_add_cancel_right] at t
  exact t.congr fun n => inv_div _ _

theorem Moves.zero : Moves 0 := ⟨Fast.zero, fun β h => by
  rw [add_zero, sub_self, Real.exp_zero]
  exact tendsto_const_nhds.congr fun n => (div_self (size_pos h n).ne').symm⟩

theorem Moves.times {f : ℕ → ℂ} (hf : Moves f) (N : ℕ) : Moves (N • f) := by
  induction N with
  | zero => rw [zero_smul]; exact Moves.zero
  | succ N ih => rw [succ_nsmul]; exact ih.add hf

theorem size_zero (n : ℕ) : size 0 n = 1 := by
  induction n with
  | zero => simp [size]
  | succ n ih =>
    have ne : (table (tilt (load 0) 0) n).det ≠ 0 := by
      rw [tilt_none, (climb Fast.zero n).2, ih]
      simp
    obtain ⟨m, -, up, e⟩ := step Fast.zero (by simp) n ne
    have one : m ≤ 1 := by simpa [fixed, poly, lift, ser] using up 0
    rw [tilt_none, (climb Fast.zero n).2, ih, ← Complex.ofReal_mul, one_mul] at e
    have s : size 0 (n + 1) = m := by rw [size, e, Complex.ofReal_re]
    exact le_antisymm (s ▸ one) (climb Fast.zero _).1

/-- The limit for all functions of this kind. -/
theorem Moves.limit {f : ℕ → ℂ} (hf : Moves f) : Tendsto (size f) atTop (𝓝 (Real.exp (energy f))) := by
  have t := hf.2 0 Fast.zero
  have z : energy 0 = 0 := by simp [energy]
  rw [z, sub_zero, zero_add] at t
  exact t.congr fun n => by rw [size_zero, div_one]

/-- Series with functions of this kind as near as one likes. -/
def Near (β : ℕ → ℂ) : Prop := ∃ (f : ℕ → ℕ → ℂ) (ε : ℕ → ℝ) (q : ℝ), 0 < q ∧ q < 1 ∧ (∀ j, Moves (f j)) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ j k, ‖β k - f j k‖ ≤ ε j * q ^ k

theorem Near.fast {β : ℕ → ℂ} (h : Near β) : Fast β := by
  obtain ⟨f, ε, q, q0, q1, m, -, b⟩ := h
  have := (m 0).1.add (γ := β - f 0) ⟨ε 0, q, q0, q1, b 0⟩
  rwa [add_sub_cancel] at this

theorem Near.add {β γ : ℕ → ℂ} (h : Near β) (h' : Near γ) : Near (β + γ) := by
  obtain ⟨f, ε, q, q0, q1, m, t, b⟩ := h
  obtain ⟨f', ε', q', q0', q1', m', t', b'⟩ := h'
  refine ⟨fun j => f j + f' j, fun j => ε j + ε' j, max q q', lt_max_of_lt_left q0, max_lt q1 q1', fun j => (m j).add (m' j), by simpa using t.add t', fun j k => ?_⟩
  show ‖β k + γ k - (f j k + f' j k)‖ ≤ (ε j + ε' j) * _
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((b j k).trans (raise (front (b j)) q0 (le_max_left _ _) k)) ((b' j k).trans (raise (front (b' j)) q0' (le_max_right _ _) k)))

theorem Near.zero : Near 0 := ⟨fun _ => 0, fun _ => 0, 1 / 2, by norm_num, by norm_num, fun _ => Moves.zero, tendsto_const_nhds, fun j k => by simp⟩

theorem Near.sum {κ : Type*} {s : Finset κ} {β : κ → ℕ → ℂ} (h : ∀ i ∈ s, Near (β i)) : Near (∑ i ∈ s, β i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Near.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The sum depends continuously on the series. -/
theorem energy_near {q : ℝ} (q0 : 0 < q) (q1 : q < 1) : ∃ B, ∀ (β γ : ℕ → ℂ) (C ε : ℝ), (∀ k, ‖β k‖ ≤ C * q ^ k) → (∀ k, ‖β k - γ k‖ ≤ ε * q ^ k) → |energy β - energy γ| ≤ B * ε * (2 * C + ε) := by
  have r1 : ‖q ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_lt_one₀ q0.le q1 two_ne_zero
  have s := (summable_pow_mul_geometric_of_norm_lt_one 1 r1).add (summable_geometric_of_norm_lt_one r1)
  refine ⟨∑' k : ℕ, ((k : ℝ) ^ 1 * (q ^ 2) ^ k + (q ^ 2) ^ k), fun β γ C ε b d => ?_⟩
  have C0 := front b
  have ε0 : 0 ≤ ε := front (β := β - γ) d
  have fβ : Fast β := ⟨C, q, q0, q1, b⟩
  have fγ : Fast γ := by
    have := fβ.sub (γ := β - γ) ⟨ε, q, q0, q1, d⟩
    rwa [sub_sub_cancel] at this
  rw [energy, energy, ← (energy_sums fβ).tsum_sub (energy_sums fγ), mul_assoc, ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm ((energy_sums fβ).sub (energy_sums fγ)).norm).trans (Summable.tsum_le_tsum (fun k => ?_) ((energy_sums fβ).sub (energy_sums fγ)).norm (s.mul_right _))
  have n1 := abs_norm_sub_norm_le (β k) (γ k)
  have n2 : ‖γ k‖ ≤ (C + ε) * q ^ k := by
    have := norm_sub_norm_le (γ k) (β k)
    rw [norm_sub_rev] at this
    nlinarith [b k, d k]
  rw [Real.norm_eq_abs, ← mul_sub, sq_sub_sq, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_of_nonneg (by positivity : 0 ≤ ‖β k‖ + ‖γ k‖)]
  calc ((k : ℝ) + 1) * ((‖β k‖ + ‖γ k‖) * |‖β k‖ - ‖γ k‖|) ≤ ((k : ℝ) + 1) * ((C * q ^ k + (C + ε) * q ^ k) * (ε * q ^ k)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add (b k) n2) (n1.trans (d k)) (abs_nonneg _) (by positivity)) (by positivity)
    _ = _ := by ring

/-- For a fixed number of rows the determinant depends continuously on the series. -/
theorem size_near {β : ℕ → ℂ} (h : Fast β) {f : ℕ → ℕ → ℂ} {ε : ℕ → ℝ} {q : ℝ} (q0 : 0 < q) (q1 : q < 1) (t : Tendsto ε atTop (𝓝 0)) (b : ∀ j k, ‖β k - f j k‖ ≤ ε j * q ^ k) (n : ℕ) :
    Tendsto (fun j => size (f j) n) atTop (𝓝 (size β n)) := by
  have hd : ∀ j, Fast (β - f j) := fun j => ⟨ε j, q, q0, q1, b j⟩
  have hf : ∀ j, Fast (f j) := fun j => by simpa using h.sub (hd j)
  have small : ∀ j z, ‖z‖ ≤ 1 → ‖ser β z - ser (f j) z‖ ≤ ε j * (1 - q)⁻¹ := fun j z hz => by
    have a := ser_add (hf j) (hd j) hz
    rw [add_sub_cancel] at a
    rw [a, add_sub_cancel_left, ser]
    refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one q0.le q1).mul_left (ε j)) fun k => ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans (b j k)
  have ts : ∀ z, ‖z‖ ≤ 1 → Tendsto (fun j => ser (f j) z) atTop (𝓝 (ser β z)) := fun z hz => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (by simpa using t.mul_const (1 - q)⁻¹)
    rw [norm_sub_rev]
    exact small j z hz
  have zr : ∀ θ, ‖rim θ‖ ≤ 1 := fun θ => by simpa using rim_mem θ
  have tl : ∀ θ, Tendsto (fun j => load (f j) θ) atTop (𝓝 (load β θ)) := fun θ => ((Complex.continuous_exp.tendsto _).comp (ts _ (zr θ))).norm.pow 2
  obtain ⟨M, hM⟩ : ∃ M, ∀ θ, ‖ser β (rim θ)‖ ≤ M := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn h.wide.good.continuousOn_ball
    exact ⟨C, fun θ => hC _ (rim_mem θ)⟩
  have ev : ∀ᶠ j in atTop, ε j * (1 - q)⁻¹ ≤ 1 := by
    have : Tendsto (fun j => ε j * (1 - q)⁻¹) atTop (𝓝 0) := by simpa using t.mul_const (1 - q)⁻¹
    exact (this.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  have entry : ∀ j k : Fin n, Tendsto (fun i => table (load (f i)) n j k) atTop (𝓝 (table (load β) n j k)) := fun j k => by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (M + 1) ^ 2) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun i => (meet_averaged (hf i).load (Mild.pow _) (Mild.pow _)).aestronglyMeasurable
    · refine ev.mono fun i hi => Eventually.of_forall fun θ => ?_
      have r1 : ‖rim θ‖ = 1 := by rw [rim, norm_circleMap_zero, abs_one]
      rw [norm_mul, norm_mul, RCLike.norm_conj, norm_pow, norm_pow, r1, one_pow, one_pow, one_mul, one_mul, Complex.norm_real, load, Real.norm_of_nonneg (by positivity)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [lift, Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      have a := norm_sub_norm_le (ser (f i) (rim θ)) (ser β (rim θ))
      rw [norm_sub_rev] at a
      linarith [hM θ, small i _ (zr θ)]
    · exact Eventually.of_forall fun θ => tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp (tl θ))
  have m : Tendsto (fun i => table (load (f i)) n) atTop (𝓝 (table (load β) n)) := tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => entry j k
  exact (Complex.continuous_re.tendsto _).comp (((continuous_id.matrix_det).tendsto _).comp m)

/-- **The strong limit theorem.** The determinants rise to `exp (∑ m |f m|²)`. -/
theorem strong {β : ℕ → ℂ} (h : Near β) : (∀ n, size β n ≤ Real.exp (energy β)) ∧ Tendsto (size β) atTop (𝓝 (Real.exp (energy β))) := by
  have hβ := h.fast
  obtain ⟨f, ε, q, q0, q1, m, t, b⟩ := h
  have hβ' := hβ
  obtain ⟨C, r, r0, r1, c⟩ := hβ'
  let s := max q r
  have s0 : 0 < s := lt_max_of_lt_left q0
  have s1 : s < 1 := max_lt q1 r1
  have b' : ∀ j k, ‖β k - f j k‖ ≤ ε j * s ^ k := fun j k => (b j k).trans (raise (front (β := β - f j) (b j)) q0 (le_max_left _ _) k)
  have c' : ∀ k, ‖β k‖ ≤ C * s ^ k := fun k => (c k).trans (raise (front c) r0 (le_max_right _ _) k)
  obtain ⟨B, hB⟩ := energy_near s0 s1
  have te : Tendsto (fun j => energy (f j)) atTop (𝓝 (energy β)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have z : Tendsto (fun j => B * ε j * (2 * C + ε j)) atTop (𝓝 0) := by simpa using (t.const_mul B).mul (t.const_add (2 * C))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) z
    rw [norm_sub_rev]
    exact hB β (f j) C (ε j) c' (b' j)
  have up : ∀ n, size β n ≤ Real.exp (energy β) := fun n => by
    refine le_of_tendsto_of_tendsto' (size_near hβ q0 q1 t b n) ((Real.continuous_exp.tendsto _).comp te) fun j => ?_
    exact (size_mono (m j).1).ge_of_tendsto (m j).limit n
  refine ⟨up, ?_⟩
  have td : Tendsto (fun j => energy (β - f j)) atTop (𝓝 0) := by
    have z : Tendsto (fun j => |B| * ε j * (2 * ε j + ε j)) atTop (𝓝 0) := by simpa using (t.const_mul |B|).mul ((t.const_mul 2).add t)
    refine squeeze_zero (fun j => tsum_nonneg fun k => by positivity) (fun j => ?_) z
    have e0 := front (β := β - f j) (b' j)
    have := hB (β - f j) 0 (ε j) (ε j) (b' j) fun k => by simpa using b' j k
    rw [show energy 0 = 0 by simp [energy], sub_zero] at this
    refine (le_abs_self _).trans (this.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B) e0) (by positivity)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (up n).trans_lt ha⟩
  have tx : Tendsto (fun j => Real.exp (energy β - energy (β - f j))) atTop (𝓝 (Real.exp (energy β))) := by
    simpa using (Real.continuous_exp.tendsto _).comp (td.const_sub (energy β))
  obtain ⟨j, hj⟩ := (tx.eventually (lt_mem_nhds ha)).exists
  have hd : Fast (β - f j) := ⟨ε j, q, q0, q1, b j⟩
  have r := (m j).2 _ hd
  rw [sub_add_cancel] at r
  refine (r.eventually (lt_mem_nhds hj)).mono fun n hn => hn.trans_le ?_
  exact div_le_self (size_pos hβ n).le (climb hd n).1

/-- A power with one factor near one. -/
theorem power_near (x : ℂ) (m : ℕ) : ‖(1 - x) ^ m - 1 + m * x‖ ≤ (m : ℝ) ^ 2 * ‖x‖ ^ 2 * (1 + ‖x‖) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (1 - x) ^ (m + 1) - 1 + ((m + 1 : ℕ) : ℂ) * x = (1 - x) * ((1 - x) ^ m - 1 + m * x) + m * x ^ 2 := by
      push_cast
      ring
    have n0 := norm_nonneg x
    have p : 1 ≤ (1 + ‖x‖) ^ (m + 1) := one_le_pow₀ (by linarith)
    have a : ‖1 - x‖ ≤ 1 + ‖x‖ := (norm_sub_le _ _).trans (by rw [norm_one])
    rw [e]
    calc ‖(1 - x) * ((1 - x) ^ m - 1 + m * x) + m * x ^ 2‖ ≤ (1 + ‖x‖) * ((m : ℝ) ^ 2 * ‖x‖ ^ 2 * (1 + ‖x‖) ^ m) + m * ‖x‖ ^ 2 * (1 + ‖x‖) ^ (m + 1) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]
            exact mul_le_mul a ih (norm_nonneg _) (by linarith)
          · rw [norm_mul, norm_pow, Complex.norm_natCast]
            exact le_mul_of_one_le_right (by positivity) p
      _ = ((m : ℝ) ^ 2 + m) * (‖x‖ ^ 2 * (1 + ‖x‖) ^ (m + 1)) := by ring
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * (‖x‖ ^ 2 * (1 + ‖x‖) ^ (m + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          push_cast
          nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      _ = _ := by ring

/-- **A geometric series is of this kind.** -/
theorem near_geometric (c : ℂ) {a : ℂ} (ha : ‖a‖ < 1) : Near fun k => c * a ^ (k + 1) := by
  obtain ⟨r, h1, r1⟩ := exists_between ha
  obtain ⟨q, h2, q1⟩ := exists_between r1
  have r0 : 0 < r := (norm_nonneg a).trans_lt h1
  have q0 : 0 < q := r0.trans h2
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) ≤ B * q ^ k := by
    have t := tendsto_self_mul_const_pow_of_lt_one (r := r / q) (by positivity) ((div_lt_one q0).mpr h2)
    obtain ⟨B, hB⟩ := t.bddAbove_range
    refine ⟨B * q, fun k => ?_⟩
    have := hB ⟨k + 1, rfl⟩
    beta_reduce at this
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have big : Tendsto (fun N : ℕ => ‖a‖ * (1 + ‖c‖ / ((N : ℝ) + 1))) atTop (𝓝 ‖a‖) := by
    have : Tendsto (fun N : ℕ => ‖c‖ / ((N : ℝ) + 1)) atTop (𝓝 0) := (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
    simpa using (this.const_add 1).const_mul ‖a‖
  obtain ⟨N₀, hN⟩ := eventually_atTop.mp (big.eventually (gt_mem_nhds h1))
  let N : ℕ → ℕ := fun j => N₀ + j + 1
  let x : ℕ → ℂ := fun j => c / (N j : ℂ)
  have nx : ∀ j, ‖x j‖ = ‖c‖ / (N j : ℝ) := fun j => by rw [norm_div, Complex.norm_natCast]
  have ax : ∀ j, ‖a‖ * (1 + ‖x j‖) < r := fun j => by
    rw [nx]
    have := hN (N₀ + j) (Nat.le_add_right _ _)
    simpa [N] using this
  have small : ∀ j, ‖a * (1 - x j)‖ < 1 := fun j => by
    rw [norm_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by rw [norm_one])) (norm_nonneg a)) ((ax j).trans r1)
  refine ⟨fun j => N j • (factor (a * (1 - x j)) + -factor a), fun j => ‖c‖ ^ 2 / (N j : ℝ) * B, q, q0, q1, fun j => ((moves_factor (small j)).add (moves_factor ha).neg).times _, ?_, fun j k => ?_⟩
  · have : Tendsto (fun j => ‖c‖ ^ 2 / (N j : ℝ)) atTop (𝓝 0) := by
      refine Tendsto.const_div_atTop (tendsto_natCast_atTop_atTop.comp ?_) _
      exact tendsto_atTop_mono (fun j => by simp only [N, id]; omega) tendsto_id
    simpa using this.mul_const B
  · have N0 : (N j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have N0' : (0 : ℝ) < N j := Nat.cast_pos.mpr (Nat.succ_pos _)
    have k0 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have k0' : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have e : c * a ^ (k + 1) - (N j • (factor (a * (1 - x j)) + -factor a)) k = (N j / ((k + 1 : ℕ) : ℂ)) * a ^ (k + 1) * ((1 - x j) ^ (k + 1) - 1 + ((k + 1 : ℕ) : ℂ) * x j) := by
      rw [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, factor, factor, nsmul_eq_mul, mul_pow]
      have : c = N j * x j := by
        simp only [x]
        field_simp
      rw [this]
      push_cast
      field_simp
      ring
    rw [e, norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
    have pn := power_near (x j) (k + 1)
    have pw : ‖a‖ ^ (k + 1) * (1 + ‖x j‖) ^ (k + 1) ≤ r ^ (k + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (ax j).le _
    calc (N j : ℝ) / ((k + 1 : ℕ) : ℝ) * ‖a‖ ^ (k + 1) * ‖(1 - x j) ^ (k + 1) - 1 + ((k + 1 : ℕ) : ℂ) * x j‖
        ≤ (N j : ℝ) / ((k + 1 : ℕ) : ℝ) * ‖a‖ ^ (k + 1) * (((k + 1 : ℕ) : ℝ) ^ 2 * ‖x j‖ ^ 2 * (1 + ‖x j‖) ^ (k + 1)) := mul_le_mul_of_nonneg_left pn (by positivity)
      _ = ‖c‖ ^ 2 / (N j : ℝ) * (((k + 1 : ℕ) : ℝ) * (‖a‖ ^ (k + 1) * (1 + ‖x j‖) ^ (k + 1))) := by
          rw [nx]
          field_simp
      _ ≤ ‖c‖ ^ 2 / (N j : ℝ) * (((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) := by gcongr
      _ ≤ ‖c‖ ^ 2 / (N j : ℝ) * (B * q ^ k) := mul_le_mul_of_nonneg_left (hB k) (by positivity)
      _ = _ := by ring

#print axioms climb
#print axioms size_pos
#print axioms row
#print axioms factor_none
#print axioms rises
#print axioms size_mono
#print axioms energy_sums
#print axioms energy_factor
#print axioms moves_factor
#print axioms Moves.add
#print axioms Moves.neg
#print axioms Moves.zero
#print axioms Moves.times
#print axioms size_zero
#print axioms Moves.limit
#print axioms Near.fast
#print axioms Near.add
#print axioms Near.zero
#print axioms Near.sum
#print axioms energy_near
#print axioms size_near
#print axioms strong
#print axioms power_near
#print axioms near_geometric
end Rising
