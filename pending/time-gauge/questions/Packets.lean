import Spans
import Curved
import Stretched

/- Packets in a closed universe. In such a universe the size and every field that moves like light swing like a pendulum, the size with the opposite sign of the energy. A bell curve stays a bell curve under this motion. Its middle goes round a circle. -/
namespace Packets
open Kasner MeasureTheory Filter Metric Flight Founded Curved Drift Spans Solved Generate Stretched
open scoped Topology InnerProductSpace ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- What pulls each quantity back to zero, and a fixed energy `E`, for instance that of light which is the same at every place. The number `w i` says how fast the quantity swings, and with which sign its energy counts. -/
noncomputable def pull (w : I → ℝ) (E : ℝ) (x : I → ℝ) : ℝ := ∑ i, w i * x i ^ 2 / 4 + E

omit [DecidableEq I] in
theorem pull_cont (w : I → ℝ) (E : ℝ) : Continuous (pull w E) := by unfold pull; fun_prop

/-- The packet with the middle `z`. Place and momentum are together one number for each quantity. -/
noncomputable def packet (z : I → ℂ) (x : I → ℝ) : ℂ := Complex.exp (∑ i, (-(x i : ℂ) ^ 2 / 4 + z i * x i - z i ^ 2 / 2))

/-- The middle goes round. -/
noncomputable def spun (w : I → ℝ) (z : I → ℂ) (t : ℝ) (i : I) : ℂ := z i * phase (t * w i)

/-- The energy of the packet that stays at zero. -/
noncomputable def rest (w : I → ℝ) (E : ℝ) : ℝ := ∑ i, w i / 2 + E

omit [DecidableEq I] in
theorem packet_smooth (z : I → ℂ) {m : WithTop ℕ∞} : ContDiff ℝ m (packet z) := by
  have o : ∀ i, ContDiff ℝ m fun x : I → ℝ => (x i : ℂ) := fun i => Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
  refine Complex.contDiff_exp.comp (ContDiff.sum fun i _ => ?_)
  exact ((((o i).pow 2).neg.div_const _).add (contDiff_const.mul (o i))).sub contDiff_const

theorem packet_slope (z : I → ℂ) (i : I) (x : I → ℝ) : HasDerivAt (fun s : ℝ => packet z (x + s • dir i)) ((-(x i : ℂ) / 2 + z i) * packet z x) 0 := by
  have a : ∀ j, HasDerivAt (fun s : ℝ => (-(((x + s • dir i) j : ℝ) : ℂ) ^ 2 / 4 + z j * ((x + s • dir i) j : ℝ) - z j ^ 2 / 2)) ((-(x j : ℂ) / 2 + z j) * (dir i j : ℝ)) 0 := fun j => by
    have l : HasDerivAt (fun s : ℝ => (((x + s • dir i) j : ℝ) : ℂ)) ((dir i j : ℝ) : ℂ) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (dir i j)).const_add (x j)).ofReal_comp
      simpa using this
    have := (((l.pow 2).neg.div_const 4).add (l.const_mul (z j))).sub_const (z j ^ 2 / 2)
    refine this.congr_deriv ?_
    simp; ring
  have q : ∑ j, (-(x j : ℂ) / 2 + z j) * (dir i j : ℝ) = -(x i : ℂ) / 2 + z i := by
    rw [Finset.sum_eq_single i (fun j _ ne => by rw [dir, Pi.single_eq_of_ne ne, Complex.ofReal_zero, mul_zero]) (fun h => absurd (Finset.mem_univ i) h), dir, Pi.single_eq_same, Complex.ofReal_one, mul_one]
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => a j).cexp.congr_deriv ?_
  rw [q, mul_comm]
  simp only [zero_smul, add_zero]; rfl

theorem slope_packet (z : I → ℂ) (i : I) : slope i (packet z) = fun x => (-(x i : ℂ) / 2 + z i) * packet z x := funext fun x => slope_of (packet_slope z i x)

theorem slope_packet' (z : I → ℂ) (i : I) (x : I → ℝ) : slope i (slope i (packet z)) x = ((-(x i : ℂ) / 2 + z i) ^ 2 - 1 / 2) * packet z x := by
  rw [slope_packet]
  have l : HasDerivAt (fun s : ℝ => -(((x + s • dir i) i : ℝ) : ℂ) / 2 + z i) (-1 / 2) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const (dir i i)).const_add (x i)).ofReal_comp.neg.div_const 2).add_const (z i)
    simpa [dir] using this
  refine slope_of ((l.mul (packet_slope z i x)).congr_deriv ?_)
  simp only [zero_smul, add_zero]; ring

/-- The constraint does to a packet what the motion of its middle asks for. -/
theorem packet_rule (w : I → ℝ) (E : ℝ) (z : I → ℂ) (x : I → ℝ) : rule w (pull w E) (packet z) x = (rest w E + ∑ i, w i * (z i * x i - z i ^ 2)) * packet z x := by
  unfold rule kin pull rest
  simp only [slope_packet']
  push_cast
  rw [← Finset.sum_neg_distrib, add_mul, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← add_assoc, ← Finset.sum_add_distrib, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype I] [DecidableEq I] in
theorem spun_zero (w : I → ℝ) (z : I → ℂ) : spun w z 0 = z := funext fun i => by unfold spun; rw [zero_mul, phase_zero, mul_one]

omit [DecidableEq I] in
/-- The packet as the time goes on. -/
theorem packet_path (w : I → ℝ) (E : ℝ) (z : I → ℂ) (x : I → ℝ) (t : ℝ) : HasDerivAt (fun t => phase (t * rest w E) * packet (spun w z t) x)
    (-Complex.I * ((rest w E + ∑ i, w i * (spun w z t i * x i - spun w z t i ^ 2)) * (phase (t * rest w E) * packet (spun w z t) x))) t := by
  have ph : ∀ a : ℝ, HasDerivAt (fun t : ℝ => phase (t * a)) (phase (t * a) * (-Complex.I * a)) t := fun a => phase_line (by simpa using (hasDerivAt_id t).mul_const a)
  have s : ∀ i, HasDerivAt (fun t => spun w z t i) (-Complex.I * w i * spun w z t i) t := fun i => ((ph (w i)).const_mul (z i)).congr_deriv (by unfold spun; ring)
  have a := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ((((s i).mul_const (x i : ℂ)).const_add (-(x i : ℂ) ^ 2 / 4)).sub (((s i).pow 2).div_const 2))).cexp
  refine ((ph (rest w E)).mul a).congr_deriv ?_
  show _ * packet (spun w z t) x + phase _ * (packet (spun w z t) x * _) = _
  have q : ∑ i, (-Complex.I * w i * spun w z t i * (x i : ℂ) - ((2 : ℕ) : ℂ) * spun w z t i ^ (2 - 1) * (-Complex.I * w i * spun w z t i) / 2) = -Complex.I * ∑ i, w i * (spun w z t i * x i - spun w z t i ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [q]; ring

theorem slope_mul {f g : (I → ℝ) → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : I) (x : I → ℝ) : slope i (fun x => f x * g x) x = slope i f x * g x + f x * slope i g x := by
  refine slope_of (((slopes (hf.differentiable le_rfl) i x).mul (slopes (hg.differentiable le_rfl) i x)).congr_deriv ?_)
  simp only [zero_smul, add_zero]

/-- What the constraint does to a product. -/
theorem rule_mul (c : I → ℝ) (W : (I → ℝ) → ℝ) {f g : (I → ℝ) → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : I → ℝ) :
    rule c W (fun x => f x * g x) x = f x * rule c W g x - ∑ i, c i * (slope i (slope i f) x * g x + 2 * slope i f x * slope i g x) := by
  have h1 : ∀ {f : (I → ℝ) → ℂ}, ContDiff ℝ 2 f → ContDiff ℝ 1 f := fun h => h.of_le one_le_two
  have s : ∀ i, slope i (slope i fun x => f x * g x) x = slope i (slope i f) x * g x + 2 * slope i f x * slope i g x + f x * slope i (slope i g) x := fun i => by
    have a := slope_smooth (m := 1) hf i
    have b := slope_smooth (m := 1) hg i
    rw [show slope i (fun x => f x * g x) = fun x => slope i f x * g x + f x * slope i g x from funext (slope_mul (h1 hf) (h1 hg) i), slope_add (a.mul (h1 hg)) ((h1 hf).mul b), slope_mul a (h1 hg), slope_mul (h1 hf) b]; ring
  unfold rule kin
  simp only [s]
  rw [mul_add, mul_neg, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

/-- The part of the quantities that is kept, when everything beyond the size `n + 1` is cut away. -/
noncomputable def share (n : ℕ) (x : I → ℝ) : ℂ := Mass.table (((n : ℝ) + 1)⁻¹ • x)

omit [DecidableEq I] in
theorem share_smooth (n : ℕ) : ContDiff ℝ 2 (share (I := I) n) := Mass.table_smooth.comp (contDiff_const_smul _)

theorem share_slope (n : ℕ) (i : I) : slope i (share n) = fun x : I → ℝ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * slope i Mass.table (((n : ℝ) + 1)⁻¹ • x) :=
  funext fun _ => Mass.slope_scale (slopes (Mass.table_smooth.differentiable one_le_two) i _)

theorem share_slope' (n : ℕ) (i : I) (x : I → ℝ) : slope i (slope i (share n)) x = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * ((((n : ℝ) + 1)⁻¹ : ℝ) * slope i (slope i Mass.table) (((n : ℝ) + 1)⁻¹ • x)) := by
  have a : ContDiff ℝ 1 (slope i (Mass.table (K := I))) := slope_smooth (m := 1) Mass.table_smooth i
  rw [share_slope, slope_smul (f := fun x => slope i Mass.table (((n : ℝ) + 1)⁻¹ • x)) (a.comp (contDiff_const_smul _)), Mass.slope_scale (slopes (a.differentiable le_rfl) i _)]

/-- The packet, cut off. -/
noncomputable def kept (z : I → ℂ) (n : ℕ) : State (volume : Measure (I → ℝ)) := cut n (packet_smooth z (m := 0)).continuous

omit [DecidableEq I] in
theorem kept_at (z : I → ℂ) (n : ℕ) (x : I → ℝ) : kept z n x = share n x * packet z x := rfl

omit [DecidableEq I] in
theorem kept_smooth (z : I → ℂ) (n : ℕ) : ContDiff ℝ 2 (kept z n) := (share_smooth n).mul (packet_smooth z)

/-- What the cut spoils. -/
noncomputable def spoil (w : I → ℝ) (z : I → ℂ) (n : ℕ) (x : I → ℝ) : ℂ := ∑ i, w i * (slope i (slope i (share n)) x * packet z x + 2 * slope i (share n) x * ((-(x i : ℂ) / 2 + z i) * packet z x))

theorem kept_rule (w : I → ℝ) (E : ℝ) (z : I → ℂ) (n : ℕ) (x : I → ℝ) : rule w (pull w E) (kept z n) x = (rest w E + ∑ i, w i * (z i * x i - z i ^ 2)) * kept z n x - spoil w z n x := by
  have := rule_mul w (pull w E) (share_smooth n) (packet_smooth z (m := 2)) x
  rw [packet_rule] at this
  refine (this.trans ?_)
  unfold spoil
  simp only [slope_packet]
  rw [kept_at]; ring

omit [DecidableEq I] in
/-- The packet lies under a bell curve. -/
theorem packet_le {z : I → ℂ} {ρ : ℝ} (hz : ∀ i, ‖z i‖ ≤ ρ) (x : I → ℝ) : ‖packet z x‖ ≤ Real.exp (Fintype.card I * (5 / 2 * ρ ^ 2)) * Real.exp (-(‖x‖ ^ 2 / 8)) := by
  unfold packet
  rw [Complex.norm_exp, ← Real.exp_add, Complex.re_sum]
  refine Real.exp_le_exp.mpr ?_
  have t : ∀ i, (-(x i : ℂ) ^ 2 / 4 + z i * x i - z i ^ 2 / 2).re ≤ 5 / 2 * ρ ^ 2 - x i ^ 2 / 8 := fun i => by
    have ρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hz i)
    have a : (z i * x i).re ≤ ρ * |x i| := (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _))
    have b : -(z i ^ 2).re ≤ ρ ^ 2 := by
      have := (abs_le.mp (Complex.abs_re_le_norm (z i ^ 2))).1
      rw [norm_pow] at this
      have := pow_le_pow_left₀ (norm_nonneg _) (hz i) 2
      linarith
    have c : (-(x i : ℂ) ^ 2 / 4).re = -(x i ^ 2) / 4 := by
      rw [show -(x i : ℂ) ^ 2 / 4 = ((-(x i ^ 2) / 4 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    have d : (z i ^ 2 / 2).re = (z i ^ 2).re / 2 := by
      rw [show z i ^ 2 / 2 = ((1 / 2 : ℝ) : ℂ) * z i ^ 2 by push_cast; ring, Complex.re_ofReal_mul]; ring
    rw [Complex.sub_re, Complex.add_re, c, d]
    nlinarith [sq_nonneg (|x i| - 4 * ρ), sq_abs (x i)]
  refine (Finset.sum_le_sum fun i _ => t i).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
  have := norm_sq_le x
  linarith

omit [Fintype I] [DecidableEq I] in
theorem bounded (F : (I → ℝ) → ℂ) (c : Continuous F) (s : HasCompactSupport F) : ∃ M, 0 ≤ M ∧ ∀ x, ‖F x‖ ≤ M := by
  obtain ⟨M, h⟩ := c.bounded_above_of_compact_support s
  exact ⟨M, (norm_nonneg _).trans (h 0), h⟩

/-- **The later the cut, the less it spoils**, for all packets whose middle is not farther out than `ρ`. -/
theorem spoil_le (w : I → ℝ) (ρ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ z : I → ℂ, (∀ i, ‖z i‖ ≤ ρ) → ∀ n x, ‖spoil w z n x‖ ≤ C / ((n : ℝ) + 1) * Real.exp (-(‖x‖ ^ 2 / 16)) := by
  have tb : ∀ i : I, ∃ M, 0 ≤ M ∧ ∀ x, ‖slope i Mass.table x‖ ≤ M := fun i => bounded _ (slope_smooth (m := 1) Mass.table_smooth i).continuous (slope_out (Mass.table_smooth.of_le one_le_two) Mass.table_out i)
  have tb' : ∀ i : I, ∃ M, 0 ≤ M ∧ ∀ x, ‖slope i (slope i Mass.table) x‖ ≤ M := fun i => bounded _ (slope_smooth (m := 0) (slope_smooth (m := 1) Mass.table_smooth i) i).continuous (slope_out (slope_smooth (m := 1) Mass.table_smooth i) (slope_out (Mass.table_smooth.of_le one_le_two) Mass.table_out i) i)
  choose M M0 hM using tb
  choose N N0 hN using tb'
  let G := Real.exp (Fintype.card I * (5 / 2 * ρ ^ 2))
  have G0 : 0 < G := Real.exp_pos _
  refine ⟨∑ i, |w i| * ((N i + 2 * M i * (8 + |ρ|)) * G), Finset.sum_nonneg fun i _ => by have := M0 i; have := N0 i; positivity, fun z hz n x => ?_⟩
  let a : ℝ := ((n : ℝ) + 1)⁻¹
  have a0 : 0 < a := by positivity
  have a1 : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  let u := Real.exp (-(‖x‖ ^ 2 / 16))
  have u0 : 0 < u := Real.exp_pos _
  have uu : Real.exp (-(‖x‖ ^ 2 / 8)) = u * u := by rw [← Real.exp_add]; congr 1; ring
  have u1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖x‖; linarith)
  have xu : ‖x‖ * u ≤ 16 := by
    have h : ‖x‖ ^ 2 / 16 + 1 ≤ Real.exp (‖x‖ ^ 2 / 16) := Real.add_one_le_exp _
    have q : Real.exp (‖x‖ ^ 2 / 16) * u = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have := mul_le_mul_of_nonneg_right h u0.le
    rw [q] at this
    nlinarith [sq_nonneg (‖x‖ - 1), mul_nonneg u0.le (sq_nonneg (‖x‖ - 1))]
  have P := packet_le hz x
  rw [uu] at P
  unfold spoil
  rw [Finset.sum_div, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [share_slope', share_slope]
  have xi : ‖(-(x i : ℂ) / 2 + z i)‖ * u ≤ 8 + |ρ| := by
    have : ‖(-(x i : ℂ) / 2 + z i)‖ ≤ ‖x‖ / 2 + |ρ| := (norm_add_le _ _).trans (add_le_add (by
      rw [norm_div, norm_neg, Complex.norm_real, Complex.norm_ofNat]; exact div_le_div_of_nonneg_right (norm_le_pi_norm x i) zero_le_two) ((hz i).trans (le_abs_self _)))
    nlinarith [mul_le_mul_of_nonneg_right this u0.le, abs_nonneg ρ]
  have m1 : ‖((a : ℝ) : ℂ) * ((a : ℝ) * slope i (slope i Mass.table) (a • x)) * packet z x‖ ≤ a * (N i * G) * u := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos a0]
    calc _ ≤ a * (a * N i) * (G * (u * u)) := by have := N0 i; gcongr; exact hN i _
      _ ≤ a * (1 * N i) * (G * (u * u)) := by have := N0 i; gcongr
      _ ≤ a * (1 * N i) * (G * (u * 1)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u1 u0.le) G0.le) (by have := N0 i; positivity)
      _ = _ := by ring
  have m2 : ‖2 * (((a : ℝ) : ℂ) * slope i Mass.table (a • x)) * ((-(x i : ℂ) / 2 + z i) * packet z x)‖ ≤ a * (2 * M i * (8 + |ρ|) * G) * u := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos a0, Complex.norm_ofNat]
    calc _ ≤ 2 * (a * M i) * (‖(-(x i : ℂ) / 2 + z i)‖ * (G * (u * u))) := by have := M0 i; gcongr; exact hM i _
      _ = 2 * (a * M i) * G * u * (‖(-(x i : ℂ) / 2 + z i)‖ * u) := by ring
      _ ≤ 2 * (a * M i) * G * u * (8 + |ρ|) := by have := M0 i; gcongr
      _ = _ := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ |w i| * (a * (N i * G) * u + a * (2 * M i * (8 + |ρ|) * G) * u) := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add m1 m2)) (abs_nonneg _)
    _ = _ := by rw [div_eq_mul_inv]; show _ = _ * a * u; ring

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J}

omit [Fintype I] [DecidableEq I] in
theorem spun_norm (w : I → ℝ) (z : I → ℂ) (t : ℝ) (i : I) : ‖spun w z t i‖ = ‖z i‖ := by unfold spun; rw [norm_mul, phase_norm, mul_one]

omit [Fintype I] [DecidableEq I] in
theorem spun_cont (w : I → ℝ) (z : I → ℂ) (i : I) : Continuous fun t => spun w z t i := continuous_const.mul (phase_cont.comp (by fun_prop))

/-- **The universe takes a packet along its circle**, whichever energy operator one takes, up to an error that goes away when the packet is cut off later and later. -/
theorem follows {w : I → ℝ} {E : ℝ} {V : ℝ → J →ₗᵢ[ℂ] J} (e : Energy j (rule w (pull w E)) V) (z : I → ℂ) : ∃ C, ∀ (n : ℕ) (t : ℝ), 0 ≤ t → ‖V t (j (kept z n)) - phase (t * rest w E) • j (kept (spun w z t) n)‖ ≤ C / ((n : ℝ) + 1) * t := by
  obtain ⟨K, K0, hK⟩ := tail I
  obtain ⟨C, C0, hC⟩ := spoil_le w (∑ i, ‖z i‖)
  have small : ∀ t i, ‖spun w z t i‖ ≤ ∑ i, ‖z i‖ := fun t i => by rw [spun_norm]; exact Finset.single_le_sum (f := fun i => ‖z i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  refine ⟨C * K, fun n t t0 => ?_⟩
  let u : ℝ → State (volume : Measure (I → ℝ)) := fun t => phase (t * rest w E) • kept (spun w z t) n
  have us : ∀ t, ContDiff ℝ 2 (u t) := fun t => contDiff_const.mul (kept_smooth (spun w z t) n)
  let b : ℝ → (I → ℝ) → ℂ := fun t x => rest w E + ∑ i, w i * (spun w z t i * x i - spun w z t i ^ 2)
  have bc : ∀ t, Continuous (b t) := fun t => by fun_prop
  let v : ℝ → State (volume : Measure (I → ℝ)) := fun t => -Complex.I • mul (bc t) (u t)
  have ch : ∀ t, ∃ d : Dom V, ins V d = j (u t) ∧ gen V d = j (ruled (pull_cont w E) w ⟨u t, us t⟩) := fun t => e.gen (us t) fun x => rfl
  choose d hd Hd using ch
  have w' : Typical.World V (ins V) (move V e.add) (gen V) (0 : Dom V →ₗ[ℂ] ℂ) := world e.none e.add e.cont fun _ _ => rfl
  have pa : ∀ t, HasDerivAt u (v t) t := fun t => by
    refine Tracks.path (F := fun t x => share n x * (phase (t * rest w E) * packet (spun w z t) x)) (F' := fun t x => share n x * (-Complex.I * (b t x * (phase (t * rest w E) * packet (spun w z t) x)))) (a := t - 1) (R := n + 1) (r := 1) (by linarith) (fun s _ x => ?_) (fun x => ?_) (fun s _ x => (packet_path w E z x s).const_mul _) (Continuous.continuousOn ?_) one_pos fun s _ x hx => ?_
    · show phase _ * (share n x * _) = _; ring
    · show -Complex.I * (b t x * (phase _ * (share n x * _))) = _; ring
    · have sc : ∀ i, Continuous fun q : ℝ × (I → ℝ) => spun w z q.1 i := fun i => (spun_cont w z i).comp continuous_fst
      have xc : ∀ i, Continuous fun q : ℝ × (I → ℝ) => ((q.2 i : ℝ) : ℂ) := fun i => by fun_prop
      have pc : Continuous fun q : ℝ × (I → ℝ) => packet (spun w z q.1) q.2 := Complex.continuous_exp.comp (continuous_finset_sum _ fun i _ => ((((xc i).pow 2).neg.div_const 4).add ((sc i).mul (xc i))).sub (((sc i).pow 2).div_const 2))
      have bc' : Continuous fun q : ℝ × (I → ℝ) => b q.1 q.2 := continuous_const.add (continuous_finset_sum _ fun i _ => continuous_const.mul (((sc i).mul (xc i)).sub ((sc i).pow 2)))
      exact ((share_smooth n).continuous.comp continuous_snd).mul (continuous_const.mul (bc'.mul ((phase_cont.comp (by fun_prop)).mul pc)))
    · have : share n x = 0 := by
        obtain ⟨i, hi⟩ : ∃ i, (n : ℝ) + 1 < ‖x i‖ := by
          by_contra h; push_neg at h
          exact absurd ((pi_norm_le_iff_of_nonneg (by positivity)).mpr h) (not_le.mpr hx)
        refine Mass.table_zero (k := i) ?_
        show 1 ≤ |((n : ℝ) + 1)⁻¹ * x i|
        rw [abs_mul, abs_of_pos (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
        exact hi.le
      show share n x * _ = 0
      rw [this, zero_mul]
  have err : ∀ t, ‖j (v t) + Complex.I • gen V (d t)‖ ≤ C * K / ((n : ℝ) + 1) := fun t => by
    rw [Hd, ← map_smul, ← map_add, j.norm_map]
    refine (hK _ (C / ((n : ℝ) + 1)) (by positivity) fun x => ?_).trans (le_of_eq (by ring))
    refine le_trans (le_of_eq ?_) (hC (spun w z t) (small t) n x)
    have r : rule w (pull w E) (u t) x = phase (t * rest w E) * rule w (pull w E) (kept (spun w z t) n) x := by
      show kin w (fun x => _ * kept (spun w z t) n x) x + _ * (_ * kept (spun w z t) n x) = _
      rw [kin_smul w _ (kept_smooth _ n)]; unfold rule; ring
    have : (v t + Complex.I • ruled (pull_cont w E) w ⟨u t, us t⟩) x = -(Complex.I * phase (t * rest w E) * spoil w (spun w z t) n x) := by
      show -Complex.I * (b t x * (phase _ * kept (spun w z t) n x)) + Complex.I * rule w (pull w E) (u t) x = _
      rw [r, kept_rule]; ring
    rw [this, norm_neg, norm_mul, norm_mul, Complex.norm_I, phase_norm, one_mul, one_mul]
  have f := Escapes.follows w' (u := d) (v := fun t => j (v t)) (t₀ := 0) (b := fun t => C * K / ((n : ℝ) + 1) * t) (b' := fun _ => C * K / ((n : ℝ) + 1)) (fun t _ => by
    rw [show (fun t => ins V (d t)) = fun t => j (u t) from funext hd]
    exact (j.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (pa t)) (by simp) (fun t _ => by simpa using (hasDerivAt_id t).const_mul (C * K / ((n : ℝ) + 1))) (fun t _ => err t) t0
  rw [hd, hd, sub_zero] at f
  have u0 : u 0 = kept z n := by show phase (0 * _) • kept (spun w z 0) n = _; rw [spun_zero, zero_mul, phase_zero, one_smul]
  rw [u0] at f
  show ‖_ - phase _ • j _‖ ≤ _
  rw [← map_smul]; exact f

#print axioms packet_rule
#print axioms spoil_le
#print axioms follows
end Packets
