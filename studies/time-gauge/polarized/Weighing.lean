import Smallest
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential

/- **One gravitational wave weighs a clock.** A clock that sits on the axis has two energies. Each energy takes its own part of the full angle, so each one gives a space of its own. If the geometry is sharp, the clock runs as in the spacetime of general relativity, whatever it weighs. A single quantum of a wave has no sharp geometry. It finds out, bit by bit, which of the two energies the clock has. The file computes this exactly, to all orders in the constant of gravity: how long the clock tells the time, and when it stops. -/
namespace Weighing
open Swaps Mirror Weave Entries Glide Evolve Faithful Regained Applied Clocks Proper Capped Superposed Smallest Emergent Paced
open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

section wave
/-- The weight of the values `x` of `e ^ (-E)` in a state with one wave. -/
noncomputable def weight (k : ℕ) (x : ℝ) : ℝ := (x ^ (k + 1) + x ^ (k + 3)) / 2

noncomputable def weight' (k : ℕ) (x : ℝ) : ℝ := ((k + 1) * x ^ k + (k + 3) * x ^ (k + 2)) / 2

theorem weight_flows (k : ℕ) : Continuous (weight k) := by unfold weight; fun_prop

theorem weight_flows' (k : ℕ) : Continuous (weight' k) := by unfold weight'; fun_prop

theorem weight_moves (k : ℕ) (x : ℝ) : HasDerivAt (weight k) (weight' k x) x := by
  refine (((hasDerivAt_pow (k + 1) x).add (hasDerivAt_pow (k + 3) x)).div_const 2).congr_deriv ?_
  rw [weight', Nat.add_sub_cancel, show k + 3 - 1 = k + 2 from rfl]
  push_cast
  ring

theorem power_sum (n : ℕ) : ∫ x in (0 : ℝ)..1, x ^ n = 1 / (n + 1) := by
  have d : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ (n + 1) / (n + 1)) (x ^ n) x := fun x _ => by
    refine ((hasDerivAt_pow (n + 1) x).div_const _).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d ((continuous_pow n).intervalIntegrable _ _)]
  simp

theorem weight_sum (k n : ℕ) : ∫ x in (0 : ℝ)..1, weight k x * x ^ n = (k + 3 + n) / ((k + 3 + n) ^ 2 - 1) := by
  have e : ∀ x : ℝ, weight k x * x ^ n = (x ^ (k + 1 + n) + x ^ (k + 3 + n)) / 2 := fun x => by rw [weight]; ring
  simp only [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ((continuous_pow _).intervalIntegrable _ _) ((continuous_pow _).intervalIntegrable _ _), power_sum, power_sum]
  push_cast
  have a : ((k : ℝ) + 3 + n) ^ 2 - 1 ≠ 0 := by nlinarith [k.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)]
  have b : (k : ℝ) + 1 + n + 1 ≠ 0 := by positivity
  have c : (k : ℝ) + 3 + n + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The sum over all powers is the integral with the phase. -/
theorem weight_phase (k : ℕ) (ω : ℝ) : HasSum (fun n : ℕ => (-(ω : ℂ) * Complex.I) ^ n / n.factorial * (((k + 3 + n) / ((k + 3 + n) ^ 2 - 1) : ℝ) : ℂ)) (∫ x in (0 : ℝ)..1, (weight k x : ℂ) * Complex.exp (-(ω : ℂ) * Complex.I * x)) := by
  let f : ℕ → C(ℝ, ℂ) := fun n => ⟨fun x => (weight k x : ℂ) * ((-(ω : ℂ) * Complex.I * x) ^ n / n.factorial), by
    have := Complex.continuous_ofReal.comp (weight_flows k)
    exact this.mul (by fun_prop)⟩
  have top : ∀ n, ‖(f n).restrict (⟨Set.uIcc (0 : ℝ) 1, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ ≤ |ω| ^ n / n.factorial := fun n => by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ⟨x, hx⟩ => ?_
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by rwa [← Set.uIcc_of_le zero_le_one]
    show ‖(weight k x : ℂ) * ((-(ω : ℂ) * Complex.I * x) ^ n / n.factorial)‖ ≤ _
    rw [norm_mul, norm_div, norm_pow, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Complex.norm_real, Complex.norm_real, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx'.1, Complex.norm_natCast]
    have w0 : 0 ≤ weight k x := by unfold weight; have := hx'.1; positivity
    have w1 : weight k x ≤ 1 := by unfold weight; have := pow_le_one₀ hx'.1 hx'.2 (n := k + 1); have := pow_le_one₀ hx'.1 hx'.2 (n := k + 3); linarith
    rw [abs_of_nonneg w0]
    refine (mul_le_of_le_one_left (by have := hx'.1; positivity) w1).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hx'.1) (mul_le_of_le_one_right (abs_nonneg _) hx'.2) n
  have h := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a := 0) (b := 1) (f := f) ((Real.summable_pow_div_factorial |ω|).of_nonneg_of_le (fun n => norm_nonneg _) top)
  have r : ∫ x in (0 : ℝ)..1, ∑' n, f n x = ∫ x in (0 : ℝ)..1, (weight k x : ℂ) * Complex.exp (-(ω : ℂ) * Complex.I * x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    show ∑' n : ℕ, (weight k x : ℂ) * ((-(ω : ℂ) * Complex.I * x) ^ n / n.factorial) = _
    rw [tsum_mul_left, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [r] at h
  refine h.congr_fun fun n => ?_
  have e : (((k + 3 + n) / ((k + 3 + n) ^ 2 - 1) : ℝ) : ℂ) = ∫ x in (0 : ℝ)..1, ((weight k x * x ^ n : ℝ) : ℂ) := by rw [intervalIntegral.integral_ofReal, weight_sum k]
  rw [e, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  show _ = (weight k x : ℂ) * ((-(ω : ℂ) * Complex.I * x) ^ n / n.factorial)
  push_cast
  ring

/-- **The phases of the many values wash out.** -/
theorem weight_fades (m : ℕ) {ω : ℝ} (ω0 : ω ≠ 0) : ‖∫ x in (0 : ℝ)..1, (weight m x : ℂ) * Complex.exp (-(ω : ℂ) * Complex.I * x)‖ ≤ 2 / |ω| := by
  let k : ℂ := -(ω : ℂ) * Complex.I
  have k0 : k ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast ω0)) Complex.I_ne_zero
  have kn : ‖k‖ = |ω| := by rw [norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, mul_one, Real.norm_eq_abs]
  have ph : ∀ x : ℝ, ‖Complex.exp (k * x)‖ = 1 := fun x => by
    rw [show k * x = ((-(ω * x) : ℝ) : ℂ) * Complex.I by simp only [k]; push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have i1 : IntervalIntegrable (weight' m) volume 0 1 := (weight_flows' m).intervalIntegrable _ _
  have w0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ weight' m x := fun x hx => by unfold weight'; have := hx.1; positivity
  have start : weight m 0 = 0 := by simp [weight]
  have stop : weight m 1 = 1 := by simp [weight]
  have total : ∫ x in (0 : ℝ)..1, weight' m x = 1 := by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => weight_moves m x) i1, start, stop, sub_zero]
  have v : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (k * x) / k) (Complex.exp (k * x)) x := fun x => by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul k).cexp.div_const k
    refine h.congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
    field_simp
  have cw : Continuous fun x => (weight m x : ℂ) := Complex.continuous_ofReal.comp (weight_flows m)
  have cw' : Continuous fun x => (weight' m x : ℂ) := Complex.continuous_ofReal.comp (weight_flows' m)
  have ce : Continuous fun x : ℝ => Complex.exp (k * x) := by fun_prop
  have both := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun x _ => (weight_moves m x).ofReal_comp.mul (v x)) (((cw'.mul (ce.div_const k)).add (cw.mul ce)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add ((cw'.mul (ce.div_const k)).intervalIntegrable _ _) ((cw.mul ce).intervalIntegrable _ _)] at both
  have parts : ∫ x in (0 : ℝ)..1, (weight m x : ℂ) * Complex.exp (k * x) = (weight m 1 : ℂ) * (Complex.exp (k * (1 : ℝ)) / k) - (weight m 0 : ℂ) * (Complex.exp (k * (0 : ℝ)) / k) - ∫ x in (0 : ℝ)..1, (weight' m x : ℂ) * (Complex.exp (k * x) / k) := eq_sub_of_add_eq' both
  show ‖∫ x in (0 : ℝ)..1, (weight m x : ℂ) * Complex.exp (k * x)‖ ≤ _
  rw [parts, start, stop, Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_one, one_mul]
  have a : ‖Complex.exp (k * (1 : ℝ)) / k‖ = 1 / |ω| := by rw [norm_div, ph, kn]
  have b : ‖∫ x in (0 : ℝ)..1, (weight' m x : ℂ) * (Complex.exp (k * x) / k)‖ ≤ 1 / |ω| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := fun x => (weight' m x : ℂ) * (Complex.exp (k * x) / k)) (g := fun x => weight' m x * (1 / |ω|)) zero_le_one (Eventually.of_forall fun x hx => by
      rw [norm_mul, norm_div, ph, kn, Complex.norm_real, Real.norm_of_nonneg (w0 x ⟨hx.1.le, hx.2⟩)]) (i1.mul_const _)
    rwa [intervalIntegral.integral_mul_const, total, one_mul] at h
  refine (norm_sub_le _ _).trans ((add_le_add a.le b).trans_eq ?_)
  ring
end wave

section quantum
/-- The factor `e ^ (-E)` of the waves. -/
noncomputable def fall : Space →L[ℂ] Space := damp 1 zero_le_one

theorem fall_self : IsSelfAdjoint fall := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y => damp_inner _ x y

/-- One quantum of a wave. The number `(k + 3) / 2` is its width in time, so that its frequencies are of the size `2 / (k + 3)`. -/
noncomputable def width (k n : ℕ) : Right := ⟨(((k + 3) / 2 + n : ℝ) : ℂ), by rw [Complex.ofReal_re]; have := k.cast_nonneg (α := ℝ); have := n.cast_nonneg (α := ℝ); linarith⟩

noncomputable def quantum (k n : ℕ) : Space := into (crossed (width k n))

theorem quantum_falls (k n : ℕ) : fall (quantum k n) = quantum k (n + 1) := by
  rw [quantum, fall, damp_into]
  refine congrArg into (Lone.lone_moved false true _ _ _ ?_)
  show (((k + 3) / 2 + n : ℝ) : ℂ) + ((1 : ℝ) : ℂ) = (((k + 3) / 2 + (n + 1 : ℕ) : ℝ) : ℂ)
  push_cast
  ring

theorem quantum_power (k n : ℕ) : (fall ^ n) (quantum k 0) = quantum k n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, quantum_falls]

theorem quantum_inner (k m n : ℕ) : ⟪quantum k m, quantum k n⟫_ℂ = (((k + 3 + (m + n)) / ((k + 3 + (m + n)) ^ 2 - 1) : ℝ) : ℂ) := by
  rw [quantum, quantum, into.inner_map_map, crossed_self]
  have e : conj (width k m).1 + (width k n).1 = ((k + 3 + (m + n) : ℝ) : ℂ) := by
    show conj (((k + 3) / 2 + m : ℝ) : ℂ) + (((k + 3) / 2 + n : ℝ) : ℂ) = _
    rw [Complex.conj_ofReal]
    push_cast
    ring
  rw [e]
  push_cast
  rfl

theorem quantum_norm (k : ℕ) : ‖quantum k 0‖ ^ 2 = (k + 3) / ((k + 3) ^ 2 - 1) := by
  have h := (square (quantum k 0)).symm.trans (quantum_inner k 0 0)
  have h' := Complex.ofReal_injective h
  simpa using h'

/-- **The overlap after a time is an integral over phases.** -/
theorem quantum_phase (k : ℕ) (ω : ℝ) : ⟪quantum k 0, drive ω fall (quantum k 0)⟫_ℂ = ∫ x in (0 : ℝ)..1, (weight k x : ℂ) * Complex.exp (-(ω : ℂ) * Complex.I * x) := by
  have a := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-(ω : ℂ) * Complex.I) • fall)).mapL (ContinuousLinearMap.apply ℂ Space (quantum k 0))).mapL (innerSL ℂ (quantum k 0))
  refine a.unique ((weight_phase k ω).congr_fun fun n => ?_)
  show ⟪quantum k 0, ((n.factorial : ℂ)⁻¹ • ((-(ω : ℂ) * Complex.I) • fall) ^ n) (quantum k 0)⟫_ℂ = _
  rw [smul_pow, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, quantum_power, inner_smul_right, inner_smul_right, quantum_inner]
  push_cast
  ring

/-- The wave as a state of length one. -/
noncomputable def one (k : ℕ) : Space := ((‖quantum k 0‖⁻¹ : ℝ) : ℂ) • quantum k 0

theorem quantum_pos (k : ℕ) : 0 < ‖quantum k 0‖ := by
  have h := quantum_norm k
  have k0 := k.cast_nonneg (α := ℝ)
  have p : 0 < ‖quantum k 0‖ ^ 2 := by rw [h]; exact div_pos (by linarith) (by nlinarith)
  exact lt_of_le_of_ne (norm_nonneg _) fun e => by rw [← e, zero_pow two_ne_zero] at p; exact lt_irrefl _ p

theorem one_norm (k : ℕ) : ‖one k‖ = 1 := by rw [one, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (quantum_pos k).ne']

/-- **After a long time the wave has changed.** -/
theorem one_fades (k : ℕ) {ω : ℝ} (ω0 : ω ≠ 0) : ‖⟪one k, drive ω fall (one k)⟫_ℂ‖ ≤ 2 * (k + 3) / |ω| := by
  have k0 := k.cast_nonneg (α := ℝ)
  have w0 : 0 < |ω| := abs_pos.mpr ω0
  have s : 0 < ((k : ℝ) + 3) ^ 2 - 1 := by nlinarith
  rw [one, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, norm_mul, quantum_phase, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_inv, ← sq, quantum_norm, inv_div]
  refine (mul_le_mul_of_nonneg_left (weight_fades k ω0) (by positivity)).trans ?_
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) w0]
  nlinarith [mul_pos w0 (by linarith : (0 : ℝ) < k + 3)]

/-- How sharp the geometry of one wave is: the factor `e ^ (-E)` is one, up to an error of the size of the frequency. -/
theorem one_near (k : ℕ) : ‖fall (one k) - ((1 : ℝ) : ℂ) • one k‖ ^ 2 ≤ 2 / (k + 3) ^ 2 := by
  have k0 := k.cast_nonneg (α := ℝ)
  have e : fall (one k) - ((1 : ℝ) : ℂ) • one k = ((‖quantum k 0‖⁻¹ : ℝ) : ℂ) • (quantum k 1 - quantum k 0) := by rw [one, map_smul, quantum_falls, Complex.ofReal_one, one_smul, smul_sub]
  have n : ‖quantum k 1 - quantum k 0‖ ^ 2 = (k + 5) / ((k + 5) ^ 2 - 1) - 2 * ((k + 4) / ((k + 4) ^ 2 - 1)) + (k + 3) / ((k + 3) ^ 2 - 1) := by
    have h := square (quantum k 1 - quantum k 0)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, quantum_inner, quantum_inner, quantum_inner, quantum_inner] at h
    refine (Complex.ofReal_injective ?_)
    rw [← h]
    push_cast
    ring
  rw [e, norm_smul, mul_pow, Complex.norm_real, norm_inv, norm_norm, inv_pow, quantum_norm, n, inv_div]
  have a : ((k : ℝ) + 3) ^ 2 - 1 ≠ 0 := by nlinarith
  have b : ((k : ℝ) + 4) ^ 2 - 1 ≠ 0 := by nlinarith
  have c : ((k : ℝ) + 5) ^ 2 - 1 ≠ 0 := by nlinarith
  have q : ((k + 3 : ℝ) ^ 2 - 1) / (k + 3) * ((k + 5) / ((k + 5) ^ 2 - 1) - 2 * ((k + 4) / ((k + 4) ^ 2 - 1)) + (k + 3) / ((k + 3) ^ 2 - 1)) = 1 / (k + 3) ^ 2 + (k + 2) / ((k + 3) * (k + 5) * (k + 6)) := by
    rw [show ((k : ℝ) + 3) ^ 2 - 1 = (k + 2) * (k + 4) by ring, show ((k : ℝ) + 4) ^ 2 - 1 = (k + 3) * (k + 5) by ring, show ((k : ℝ) + 5) ^ 2 - 1 = (k + 4) * (k + 6) by ring]
    field_simp
    ring
  rw [q]
  have r : (k + 2 : ℝ) / ((k + 3) * (k + 5) * (k + 6)) ≤ 1 / (k + 3) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg k0 k0, mul_nonneg (mul_nonneg k0 k0) k0]
  calc _ ≤ 1 / ((k : ℝ) + 3) ^ 2 + 1 / (k + 3) ^ 2 := add_le_add_left r _
    _ = _ := by ring

/-- **For a short time the wave has not changed**, up to a phase. -/
theorem one_stays (k : ℕ) (ω : ℝ) : 1 - ω ^ 2 / (k + 3) ^ 2 ≤ ‖⟪one k, drive ω fall (one k)⟫_ℂ‖ := by
  have near := drive_near fall_self ω 1 (one k)
  set z := Complex.exp (-(ω : ℂ) * Complex.I * (1 : ℝ))
  have z1 : ‖z‖ = 1 := by
    show ‖Complex.exp (-(ω : ℂ) * Complex.I * (1 : ℝ))‖ = 1
    rw [show -(ω : ℂ) * Complex.I * (1 : ℝ) = ((-ω : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have n := pow_le_pow_left₀ (norm_nonneg _) near 2
  rw [mul_pow, sq_abs] at n
  have m := n.trans (mul_le_mul_of_nonneg_left (one_near k) (sq_nonneg ω))
  have s := norm_sub_sq (𝕜 := ℂ) (drive ω fall (one k)) (z • one k)
  rw [drive_keeps fall_self, norm_smul, z1, one_norm, one_mul, one_pow, inner_smul_right] at s
  have r : RCLike.re (z * ⟪drive ω fall (one k), one k⟫_ℂ) ≤ ‖⟪one k, drive ω fall (one k)⟫_ℂ‖ := by
    refine (RCLike.re_le_norm _).trans_eq ?_
    rw [norm_mul, z1, one_mul, ← inner_conj_symm, RCLike.norm_conj]
  have t : ω ^ 2 * (2 / (k + 3) ^ 2) = 2 * (ω ^ 2 / (k + 3) ^ 2) := by ring
  rw [t] at m
  linarith
end quantum

section clock
variable {b : ℝ} (hb : 1 / 2 < b)

/-- **A clock on the axis that bends space.** It has two states. In the state `l` it takes the part `a l` of the full angle, which is `4 G` times its energy. This is the operator for the angle that is left in the whole space, waves and clock together. There is no other clock near the axis, and the time is counted far away. -/
noncomputable def whole (a : Bool → ℝ) (N : ℕ) (Λ Q c : ℝ) : World Bool →L[ℂ] World Bool := many fun l => left hb (a l) (fun j : Fin 0 => j.elim0) N Λ Q (fun j => j.elim0) c

theorem alone_axis (a : ℝ) (N : ℕ) (Λ Q c : ℝ) : left hb a (fun j : Fin 0 => j.elim0) N Λ Q (fun j => j.elim0) c = ((1 - a : ℝ) : ℂ) • fall := by
  ext x
  show Smallest.half (rest hb a (fun j : Fin 0 => j.elim0) N Λ Q (fun j => j.elim0) c (half x)) = ((1 - a : ℝ) : ℂ) • damp 1 zero_le_one x
  rw [rest, Total.load, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, ContinuousLinearMap.smul_apply, map_smul, ContinuousLinearMap.one_apply, Smallest.half, damp_twice]
  congr 3
  norm_num

/-- The state of the clock and the waves after the time `T` far away, if the clock starts with both energies and the waves in the state `v`. It is driven by the energy, which is one minus the angle that is left. The one only gives a phase that is the same for all, and we leave it out. -/
noncomputable def later (a : Bool → ℝ) (N : ℕ) (Λ Q c T : ℝ) (v : Space) : World Bool := drive (-T) (whole hb a N Λ Q c) (beside start v)

/-- **What the clock shows.** This is the part of the state of the clock alone that tells the time. Only the difference of the two parts of the angle counts, not the weight of the clock. -/
theorem shows (a : Bool → ℝ) (N : ℕ) (Λ Q c T : ℝ) (v : Space) : Superposed.alone (later hb a N Λ Q c T v) true false = 1 / 2 * ⟪v, drive (T * (a true - a false)) fall v⟫_ℂ := by
  have h : ∀ l, later hb a N Λ Q c T v l = (((√2)⁻¹ : ℝ) : ℂ) • drive (-T * (1 - a l)) fall v := fun l => by
    rw [later, whole, many_drive, alone_axis]
    show drive (-T) (((1 - a l : ℝ) : ℂ) • fall) ((((√2)⁻¹ : ℝ) : ℂ) • v) = _
    rw [map_smul, drive, drive, smul_smul]
    congr 4
    push_cast
    ring
  rw [Superposed.alone, h, h, inner_smul_left, inner_smul_right, between fall_self, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  congr 1
  · push_cast; norm_num
  · congr 3; ring

/-- In a sharp geometry the factor `e ^ (-E)` is sharp. -/
theorem fall_steady {u : ℝ → Waves} {M : Bool → Bool → ℝ → ℂ} {E : ℝ} {H γ : ℝ → ℝ → ℝ} (g : Known u M E H γ) : Steady u (fun _ => fall) (Real.exp (-E) : ℂ) := ⟨⟨‖fall‖, fun _ => le_rfl⟩, by
  refine (g.energy.congr_left fun c => ?_).congr_right (fun c => rfl) |>.trans_isBigO ?_
  · show into (slide (ahead 1 zero_le_one) (u c)) - _ = damp 1 zero_le_one (into (u c)) - _
    rw [damp_into]
  · exact Asymptotics.isBigO_of_le _ fun c => (into.norm_map (u c)).ge⟩

/-- **In a sharp geometry the clock runs as general relativity says, whatever it weighs.** The two states of the clock give two different spaces, but the clock stays in a state of its own. It shows the time `e ^ (-E) * T`. -/
theorem runs {u : ℝ → Waves} {M : Bool → Bool → ℝ → ℂ} {E : ℝ} {H γ : ℝ → ℝ → ℝ} (g : Known u M E H γ) (a : Bool → ℝ) (N : ℕ) (Λ Q T : ℝ) :
    Tendsto (fun c => Superposed.alone (later hb a N Λ Q c T (unit u c)) true false) atTop (𝓝 (1 / 2 * Complex.exp (-Complex.I * ((a true - a false) * (Real.exp (-E) * T) : ℝ)))) := by
  set ω := T * (a true - a false)
  have t := (steady_unit (fall_steady g)).const_mul |ω|
  rw [mul_zero] at t
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t)
  filter_upwards [unit_norm g.there] with c n
  have d := drive_near fall_self ω (Real.exp (-E)) (unit u c)
  have e : Superposed.alone (later hb a N Λ Q c T (unit u c)) true false - 1 / 2 * Complex.exp (-Complex.I * ((a true - a false) * (Real.exp (-E) * T) : ℝ)) = 1 / 2 * ⟪unit u c, drive ω fall (unit u c) - Complex.exp (-(ω : ℂ) * Complex.I * (Real.exp (-E) : ℝ)) • unit u c⟫_ℂ := by
    rw [shows, inner_sub_right, inner_smul_right, square, n, one_pow, Complex.ofReal_one, mul_one, mul_sub]
    simp only [ω]
    push_cast
    ring_nf
  rw [e, norm_mul]
  have h := norm_inner_le_norm (𝕜 := ℂ) (unit u c) (drive ω fall (unit u c) - Complex.exp (-(ω : ℂ) * Complex.I * (Real.exp (-E) : ℝ)) • unit u c)
  rw [n, one_mul] at h
  have half : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  exact (mul_le_of_le_one_left (norm_nonneg _) half).trans (h.trans d)

/-- **One wave stops the clock.** The clock shares the space with one quantum of a gravitational wave. The number `(k + 3) / 2` is the width of the wave in time. After the time `T` the part that tells the time is at most `(k + 3) / (T |Δ|)`, where `Δ` is the difference of the two parts of the angle. So it goes to zero. The weights of the clock may be of any size, and no approximation is made. -/
theorem stops (k : ℕ) (a : Bool → ℝ) (N : ℕ) (Λ Q c : ℝ) {T : ℝ} (T0 : 0 < T) (ne : a true ≠ a false) : ‖Superposed.alone (later hb a N Λ Q c T (one k)) true false‖ ≤ (k + 3) / (T * |a true - a false|) := by
  have d : a true - a false ≠ 0 := sub_ne_zero.mpr ne
  have h := one_fades k (mul_ne_zero T0.ne' d)
  rw [abs_mul, abs_of_pos T0] at h
  rw [shows, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  calc _ ≤ 1 / 2 * (2 * (k + 3) / (T * |a true - a false|)) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

/-- **Until then the clock runs.** For times that are short against the same time, the clock keeps nearly all of it. -/
theorem lasts (k : ℕ) (a : Bool → ℝ) (N : ℕ) (Λ Q c T : ℝ) : 1 / 2 * (1 - (T * |a true - a false| / (k + 3)) ^ 2) ≤ ‖Superposed.alone (later hb a N Λ Q c T (one k)) true false‖ := by
  rw [shows, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans (le_of_eq ?_) (one_stays k _)
  rw [div_pow, mul_pow, sq_abs, mul_pow]
end clock

#print axioms weight_flows
#print axioms weight_flows'
#print axioms weight_moves
#print axioms power_sum
#print axioms weight_sum
#print axioms weight_phase
#print axioms weight_fades
#print axioms fall_self
#print axioms quantum_falls
#print axioms quantum_power
#print axioms quantum_inner
#print axioms quantum_norm
#print axioms quantum_phase
#print axioms quantum_pos
#print axioms one_norm
#print axioms one_fades
#print axioms one_near
#print axioms one_stays
#print axioms alone_axis
#print axioms shows
#print axioms fall_steady
#print axioms runs
#print axioms stops
#print axioms lasts
end Weighing
