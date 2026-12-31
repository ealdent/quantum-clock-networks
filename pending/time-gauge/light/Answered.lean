import Calmbody

/- **A body with finitely many levels on which the light acts cannot nearly commute with its energy and with the force.** `Stirring.Answer` says how much the energy `h` and a force `X` together do to a state of the body. Here this is said for a state `v` of any size and a force of any size (`answer_point`), and then for the mean over all states of the light (`strength_le`, `force_le`). The result bounds the strength of the light on the body by the means of the two commutators of `Calmbody`. -/
namespace Answered
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open Friedmann (step step_at)
open Standstill (acts)
open Pushed Stirring
open Courses Meanbound Bodycourse Drifting Calmbody

variable {Ω : Type*} [MeasurableSpace Ω] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem own_zero : own (0 : W) = 0 := ContinuousLinearMap.ext fun w => by
  rw [own, step_at, smul_zero, ContinuousLinearMap.zero_apply]

theorem acts_zero (A : W →L[ℂ] W) : acts A 0 = 0 := by simp [acts]

theorem acts_num (c : ℂ) (A B : W →L[ℂ] W) : acts A (c • B) = c • acts A B := by
  simp only [acts, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- For a state of the size one, the commutator with its operator gives what `A` does to the state. -/
theorem acts_unit {q : W} (one : ‖q‖ = 1) (A : W →L[ℂ] W) : acts A (own q) q = pushed A q := by
  simp only [acts, own, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, step_at, inner_self_eq_norm_sq_to_K, one, pushed]
  simp

theorem pushed_scaled {q : W} (one : ‖q‖ = 1) (A : W →L[ℂ] W) (ρ : ℝ) : ρ ^ 2 * ‖pushed A q‖ ≤ ‖acts A (own (ρ • q))‖ := by
  have e : own (ρ • q) = ((ρ : ℂ) * ρ) • own q := by
    rw [own, ← Complex.coe_smul, step_smul_left, step_smul_right, Complex.conj_ofReal, smul_smul, own]
  have k := (acts A (own (ρ • q))).le_opNorm q
  rw [one, mul_one, e, acts_num, ContinuousLinearMap.smul_apply, acts_unit one, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul_abs_self] at k
  rw [sq, e, acts_num]
  exact k

/-- What `A` does to the state along `v`, with the weight of `v`. -/
theorem pushed_le_acts (A : W →L[ℂ] W) {v : W} (v0 : v ≠ 0) : ‖v‖ ^ 2 * ‖pushed A (‖v‖⁻¹ • v)‖ ≤ ‖acts A (own v)‖ := by
  have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr v0
  have one : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  have k := pushed_scaled one A ‖v‖
  rwa [smul_smul, mul_inv_cancel₀ n0, one_smul] at k

/-- **The answer of the body, for a state and a force of any size.** `m` is the size of the field, and the force `X` is at most `d * m`. -/
theorem answer_point {h : W →L[ℂ] W} {D : Submodule ℝ (W →L[ℂ] W)} {d c e : ℝ} (ans : Answer h D d c e) {X : W →L[ℂ] W} (hX : X ∈ D) {m : ℝ} (m0 : 0 ≤ m) (le : ‖X‖ ≤ d * m) (v : W) :
    c * ‖X v‖ ^ 2 ≤ c * e * (m ^ 2 * ‖v‖ ^ 2) + m ^ 2 * ‖acts h (own v)‖ + m * ‖acts X (own v)‖ := by
  by_cases v0 : v = 0
  · simp [v0, own_zero, acts_zero]
  by_cases mz : m = 0
  · have X0 : X = 0 := norm_le_zero_iff.mp (by rw [mz, mul_zero] at le; exact le)
    simp [mz, X0]
  have mp : 0 < m := lt_of_le_of_ne m0 (Ne.symm mz)
  have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr v0
  have np : 0 < ‖v‖ := norm_pos_iff.mpr v0
  set q : W := ‖v‖⁻¹ • v with hq
  have one : ‖q‖ = 1 := by rw [hq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  have small : ‖m⁻¹ • X‖ ≤ d := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg m0, inv_mul_le_iff₀ mp, mul_comm]
    exact le
  have a := ans q one (m⁻¹ • X) (D.smul_mem _ hX) small
  have Xq : ‖(m⁻¹ • X) q‖ = m⁻¹ * (‖v‖⁻¹ * ‖X v‖) := by
    rw [ContinuousLinearMap.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg m0, hq, ← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm]
  rw [pushed_real, abs_of_pos (inv_pos.mpr mp), Xq] at a
  have b1 := mul_le_mul_of_nonneg_left (pushed_le_acts h v0) (sq_nonneg m)
  have b2 := mul_le_mul_of_nonneg_left (pushed_le_acts X v0) m0
  have key := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ m ^ 2 * ‖v‖ ^ 2)
  have l : m ^ 2 * ‖v‖ ^ 2 * (c * ((m⁻¹ * (‖v‖⁻¹ * ‖X v‖)) ^ 2 - e)) = c * ‖X v‖ ^ 2 - c * e * (m ^ 2 * ‖v‖ ^ 2) := by
    field_simp
  have r : m ^ 2 * ‖v‖ ^ 2 * (‖pushed h q‖ + m⁻¹ * ‖pushed X q‖) = m ^ 2 * (‖v‖ ^ 2 * ‖pushed h q‖) + m * (‖v‖ ^ 2 * ‖pushed X q‖) := by
    field_simp
  rw [l, r] at key
  linarith

/-- The same, divided by the size of the field. -/
theorem answer_first {h : W →L[ℂ] W} {D : Submodule ℝ (W →L[ℂ] W)} {d c e : ℝ} (ans : Answer h D d c e) {X : W →L[ℂ] W} (hX : X ∈ D) {m : ℝ} (m0 : 0 ≤ m) (le : ‖X‖ ≤ d * m) (v : W) :
    c * (m⁻¹ * ‖X v‖ ^ 2) ≤ c * e * (m * ‖v‖ ^ 2) + m * ‖acts h (own v)‖ + ‖acts X (own v)‖ := by
  have k := answer_point ans hX m0 le v
  by_cases mz : m = 0
  · rw [mz, inv_zero, zero_mul, mul_zero, zero_mul, mul_zero, zero_mul, zero_add, zero_add]
    exact norm_nonneg _
  have k' := mul_le_mul_of_nonneg_left k (inv_nonneg.mpr m0)
  have l : m⁻¹ * (c * ‖X v‖ ^ 2) = c * (m⁻¹ * ‖X v‖ ^ 2) := by ring
  have r : m⁻¹ * (c * e * (m ^ 2 * ‖v‖ ^ 2) + m ^ 2 * ‖acts h (own v)‖ + m * ‖acts X (own v)‖) = c * e * (m * ‖v‖ ^ 2) + m * ‖acts h (own v)‖ + ‖acts X (own v)‖ := by
    field_simp
  rw [l, r] at k'
  exact k'

/-- **The answer with the field capped at the size one.** Here the right side does not contain the size of the field. -/
theorem answer_capped {h : W →L[ℂ] W} {D : Submodule ℝ (W →L[ℂ] W)} {d c e : ℝ} (ans : Answer h D d c e) {X : W →L[ℂ] W} (hX : X ∈ D) {m : ℝ} (m0 : 0 ≤ m) (le : ‖X‖ ≤ d * m) (v : W) :
    c * (min 1 m * (m⁻¹ ^ 2 * ‖X v‖ ^ 2 - e * ‖v‖ ^ 2)) ≤ ‖acts h (own v)‖ + ‖acts X (own v)‖ := by
  have k := answer_point ans hX m0 le v
  have H1 := norm_nonneg (acts h (own v))
  have H2 := norm_nonneg (acts X (own v))
  by_cases mz : m = 0
  · rw [mz, min_eq_right zero_le_one, zero_mul, mul_zero]
    linarith
  have mp : 0 < m := lt_of_le_of_ne m0 (Ne.symm mz)
  rcases le_total 1 m with big | small
  · rw [min_eq_left big, one_mul]
    have k' := mul_le_mul_of_nonneg_left k (sq_nonneg m⁻¹)
    have l : m⁻¹ ^ 2 * (c * ‖X v‖ ^ 2) = c * (m⁻¹ ^ 2 * ‖X v‖ ^ 2) := by ring
    have r : m⁻¹ ^ 2 * (c * e * (m ^ 2 * ‖v‖ ^ 2) + m ^ 2 * ‖acts h (own v)‖ + m * ‖acts X (own v)‖) = c * e * ‖v‖ ^ 2 + ‖acts h (own v)‖ + m⁻¹ * ‖acts X (own v)‖ := by
      field_simp
    rw [l, r] at k'
    have i : m⁻¹ * ‖acts X (own v)‖ ≤ ‖acts X (own v)‖ := mul_le_of_le_one_left H2 (inv_le_one_of_one_le₀ big)
    linarith
  · rw [min_eq_right small]
    have k' := mul_le_mul_of_nonneg_left k (inv_nonneg.mpr m0)
    have l : m⁻¹ * (c * ‖X v‖ ^ 2) = c * (m * (m⁻¹ ^ 2 * ‖X v‖ ^ 2)) := by
      field_simp
    have r : m⁻¹ * (c * e * (m ^ 2 * ‖v‖ ^ 2) + m ^ 2 * ‖acts h (own v)‖ + m * ‖acts X (own v)‖) = c * (m * (e * ‖v‖ ^ 2)) + m * ‖acts h (own v)‖ + ‖acts X (own v)‖ := by
      field_simp
    rw [l, r] at k'
    have i : m * ‖acts h (own v)‖ ≤ ‖acts h (own v)‖ := mul_le_of_le_one_left H1 small
    have e3 : c * (m * (m⁻¹ ^ 2 * ‖X v‖ ^ 2 - e * ‖v‖ ^ 2)) = c * (m * (m⁻¹ ^ 2 * ‖X v‖ ^ 2)) - c * (m * (e * ‖v‖ ^ 2)) := by ring
    rw [e3]
    linarith

section means
variable {μ : Measure Ω} {F : Ω → W →L[ℂ] W} {x : Ω → W} {h : W →L[ℂ] W} {n : Ω → ℝ} {D : Submodule ℝ (W →L[ℂ] W)} {d c e K a b : ℝ}

theorem energy_meas (h : W →L[ℂ] W) (mx : StronglyMeasurable x) : Measurable fun z => ‖acts h (own (x z))‖ := by
  have co : Continuous fun v : W => acts h (own v) := (continuous_const.mul own_flows).sub (own_flows.mul continuous_const)
  exact (co.comp_stronglyMeasurable mx).norm.measurable

theorem force_meas (h : W →L[ℂ] W) (mx : StronglyMeasurable x) (mF : StronglyMeasurable F) : Measurable fun z => ‖acts (h + F z) (own (x z))‖ := by
  have mo : StronglyMeasurable fun z => own (x z) := own_flows.comp_stronglyMeasurable mx
  have mA : StronglyMeasurable fun z => h + F z := stronglyMeasurable_const.add mF
  have k : StronglyMeasurable fun z => acts (h + F z) (own (x z)) := (mA.mul mo).sub (mo.mul mA)
  exact k.norm.measurable

theorem energy_small (h : W →L[ℂ] W) (v : W) : ‖acts h (own v)‖ ≤ 2 * ‖h‖ * ‖v‖ ^ 2 := (acts_small _ _).trans (mul_le_mul_of_nonneg_left (own_small v) (by positivity))

/-- The mean of the field times the commutator with the energy. -/
theorem field_energy (mx : StronglyMeasurable x) (mn : Measurable n) (n0 : ∀ z, 0 ≤ n z) (field : Atmost μ (fun z => n z ^ 2 * ‖x z‖ ^ 2) (K ^ 2)) (Hh : Atmost μ (fun z => ‖acts h (own (x z))‖) a) :
    Atmost μ (fun z => n z * ‖acts h (own (x z))‖) (√(2 * ‖h‖ * K ^ 2) * √a) := by
  have mα := energy_meas h mx
  have hf : Atmost μ (fun z => (n z * √‖acts h (own (x z))‖) ^ 2) (2 * ‖h‖ * K ^ 2) := (field.const_mul (k := 2 * ‖h‖) (by positivity)).mono fun z => by
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    have k := mul_le_mul_of_nonneg_left (energy_small h (x z)) (sq_nonneg (n z))
    linarith
  have hg : Atmost μ (fun z => √‖acts h (own (x z))‖ ^ 2) a := Hh.mono fun z => by rw [Real.sq_sqrt (norm_nonneg _)]
  exact (cs (mn.mul mα.sqrt) mα.sqrt (fun z => mul_nonneg (n0 z) (Real.sqrt_nonneg _)) (fun z => Real.sqrt_nonneg _) hf hg).mono fun z => by
    rw [mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]

/-- **The strength of the light on the body, counted once in the field.** `(n z)⁻¹ * ‖F z (x z)‖ ^ 2` is the size of the field times the square of what the force of a field of the size one does to the state. Its mean is small if the means `a` and `b` of the two commutators are small. -/
theorem strength_le (mx : StronglyMeasurable x) (mn : Measurable n) (n0 : ∀ z, 0 ≤ n z) (force : ∀ z, ‖F z‖ ≤ d * n z) (inD : ∀ z, F z ∈ D) (ans : Answer h D d c e) (c0 : 0 < c) (e0 : 0 ≤ e) (weight : Atmost μ (fun z => ‖x z‖ ^ 2) 1) (K0 : 0 ≤ K) (field : Atmost μ (fun z => n z ^ 2 * ‖x z‖ ^ 2) (K ^ 2))
    (a0 : 0 ≤ a) (Hh : Atmost μ (fun z => ‖acts h (own (x z))‖) a) (b0 : 0 ≤ b) (HF : Atmost μ (fun z => ‖acts (h + F z) (own (x z))‖) b) :
    Atmost μ (fun z => (n z)⁻¹ * ‖F z (x z)‖ ^ 2) (e * K + (√(2 * ‖h‖ * K ^ 2) * √a + a + b) / c) := by
  have mnx : Measurable fun z => ‖x z‖ := mx.norm.measurable
  have mα := energy_meas h mx
  have M1 : Atmost μ (fun z => n z * ‖x z‖ * ‖x z‖) K := (cs (mn.mul mnx) mnx (fun z => mul_nonneg (n0 z) (norm_nonneg _)) (fun z => norm_nonneg _) (field.mono fun z => by rw [mul_pow]) weight).weaken (le_of_eq (by rw [Real.sqrt_sq K0, Real.sqrt_one, mul_one]))
  have M2 := field_energy mx mn n0 field Hh
  have ce : 0 ≤ c * e := mul_nonneg c0.le e0
  have p2 : 0 ≤ √(2 * ‖h‖ * K ^ 2) * √a := by positivity
  have T1 : Atmost μ (fun z => c * e * (n z * ‖x z‖ * ‖x z‖)) (c * e * K) := M1.const_mul ce
  have m1 : Measurable fun z => c * e * (n z * ‖x z‖ * ‖x z‖) := ((mn.mul mnx).mul mnx).const_mul _
  have m2 : Measurable fun z => n z * ‖acts h (own (x z))‖ := mn.mul mα
  have S12 : Atmost μ (fun z => c * e * (n z * ‖x z‖ * ‖x z‖) + n z * ‖acts h (own (x z))‖) (c * e * K + √(2 * ‖h‖ * K ^ 2) * √a) := T1.add M2 m1 (mul_nonneg ce K0) p2
  have S123 : Atmost μ (fun z => c * e * (n z * ‖x z‖ * ‖x z‖) + n z * ‖acts h (own (x z))‖ + ‖acts h (own (x z))‖) (c * e * K + √(2 * ‖h‖ * K ^ 2) * √a + a) := S12.add Hh (m1.add m2) (add_nonneg (mul_nonneg ce K0) p2) a0
  have tot := S123.add HF ((m1.add m2).add mα) (add_nonneg (add_nonneg (mul_nonneg ce K0) p2) a0) b0
  refine ((tot.const_mul (inv_nonneg.mpr c0.le)).weaken (le_of_eq ?_)).mono fun z => ?_
  · field_simp
    ring
  · have k := answer_first ans (inD z) (n0 z) (force z) (x z)
    have e2 : n z * ‖x z‖ ^ 2 = n z * ‖x z‖ * ‖x z‖ := by ring
    rw [e2] at k
    have g : ‖acts (F z) (own (x z))‖ ≤ ‖acts (h + F z) (own (x z))‖ + ‖acts h (own (x z))‖ := by
      have e : acts (F z) (own (x z)) = acts (h + F z) (own (x z)) - acts h (own (x z)) := by rw [acts_plus]; abel
      rw [e]
      exact norm_sub_le _ _
    refine (le_inv_mul_iff₀ c0).mpr ?_
    linarith

/-- **The mean square of the force on the body.** `M` bounds the mean of the fourth power of the field. -/
theorem force_le {M : ℝ} (mx : StronglyMeasurable x) (mF : StronglyMeasurable F) (mn : Measurable n) (n0 : ∀ z, 0 ≤ n z) (d0 : 0 ≤ d) (force : ∀ z, ‖F z‖ ≤ d * n z) (inD : ∀ z, F z ∈ D) (ans : Answer h D d c e) (c0 : 0 < c) (e0 : 0 ≤ e) (K0 : 0 ≤ K) (field : Atmost μ (fun z => n z ^ 2 * ‖x z‖ ^ 2) (K ^ 2)) (quart : Atmost μ (fun z => n z ^ 4 * ‖x z‖ ^ 2) M)
    (Hh : Atmost μ (fun z => ‖acts h (own (x z))‖) a) (HF : Atmost μ (fun z => ‖acts (h + F z) (own (x z))‖) b) :
    Atmost μ (fun z => ‖F z (x z)‖ ^ 2) (e * K ^ 2 + (√(2 * ‖h‖ * M) * √a + √(2 * ‖h‖ * K ^ 2) * √a + √(2 * ‖h‖ * K ^ 2 + 2 * d * (K * √M)) * √b) / c) := by
  have mnx : Measurable fun z => ‖x z‖ := mx.norm.measurable
  have mα := energy_meas h mx
  have mβ := force_meas h mx mF
  have hn0 := norm_nonneg h
  have ce : 0 ≤ c * e := mul_nonneg c0.le e0
  -- the fourth power of the field with the commutator of the energy
  have N2 : Atmost μ (fun z => n z ^ 2 * ‖acts h (own (x z))‖) (√(2 * ‖h‖ * M) * √a) := by
    have hf : Atmost μ (fun z => (n z ^ 2 * √‖acts h (own (x z))‖) ^ 2) (2 * ‖h‖ * M) := (quart.const_mul (k := 2 * ‖h‖) (by positivity)).mono fun z => by
      have e4 : (n z ^ 2) ^ 2 = n z ^ 4 := by ring
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _), e4]
      have k := mul_le_mul_of_nonneg_left (energy_small h (x z)) (by positivity : 0 ≤ n z ^ 4)
      linarith
    have hg : Atmost μ (fun z => √‖acts h (own (x z))‖ ^ 2) a := Hh.mono fun z => by rw [Real.sq_sqrt (norm_nonneg _)]
    exact (cs ((mn.pow_const 2).mul mα.sqrt) mα.sqrt (fun z => by positivity) (fun z => Real.sqrt_nonneg _) hf hg).mono fun z => by
      rw [mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
  have N3 := field_energy mx mn n0 field Hh
  -- the third power of the field
  have M3 : Atmost μ (fun z => n z * ‖x z‖ * (n z ^ 2 * ‖x z‖)) (K * √M) :=
    (cs (mn.mul mnx) ((mn.pow_const 2).mul mnx) (fun z => mul_nonneg (n0 z) (norm_nonneg _)) (fun z => by positivity) (field.mono fun z => by rw [mul_pow]) (quart.mono fun z => le_of_eq (by ring))).weaken (le_of_eq (by rw [Real.sqrt_sq K0]))
  have N4 : Atmost μ (fun z => n z * ‖acts (h + F z) (own (x z))‖) (√(2 * ‖h‖ * K ^ 2 + 2 * d * (K * √M)) * √b) := by
    have both : Atmost μ (fun z => 2 * ‖h‖ * (n z ^ 2 * ‖x z‖ ^ 2) + 2 * d * (n z * ‖x z‖ * (n z ^ 2 * ‖x z‖))) (2 * ‖h‖ * K ^ 2 + 2 * d * (K * √M)) :=
      (field.const_mul (k := 2 * ‖h‖) (by positivity)).add (M3.const_mul (k := 2 * d) (by positivity)) (((mn.pow_const 2).mul (mnx.pow_const 2)).const_mul _) (by positivity) (by positivity)
    have hf : Atmost μ (fun z => (n z * √‖acts (h + F z) (own (x z))‖) ^ 2) (2 * ‖h‖ * K ^ 2 + 2 * d * (K * √M)) := both.mono fun z => by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      have k1 : ‖acts (h + F z) (own (x z))‖ ≤ 2 * (‖h‖ + d * n z) * ‖x z‖ ^ 2 :=
        (acts_small _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_left (force z) _)) zero_le_two) (own_small _) (norm_nonneg _) (mul_nonneg zero_le_two (add_nonneg hn0 (mul_nonneg d0 (n0 z)))))
      have k := mul_le_mul_of_nonneg_left k1 (sq_nonneg (n z))
      have e : n z ^ 2 * (2 * (‖h‖ + d * n z) * ‖x z‖ ^ 2) = 2 * ‖h‖ * (n z ^ 2 * ‖x z‖ ^ 2) + 2 * d * (n z * ‖x z‖ * (n z ^ 2 * ‖x z‖)) := by ring
      linarith
    have hg : Atmost μ (fun z => √‖acts (h + F z) (own (x z))‖ ^ 2) b := HF.mono fun z => by rw [Real.sq_sqrt (norm_nonneg _)]
    exact (cs (mn.mul mβ.sqrt) mβ.sqrt (fun z => mul_nonneg (n0 z) (Real.sqrt_nonneg _)) (fun z => Real.sqrt_nonneg _) hf hg).mono fun z => by
      rw [mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
  have p2 : 0 ≤ √(2 * ‖h‖ * M) * √a := by positivity
  have p3 : 0 ≤ √(2 * ‖h‖ * K ^ 2) * √a := by positivity
  have p4 : 0 ≤ √(2 * ‖h‖ * K ^ 2 + 2 * d * (K * √M)) * √b := by positivity
  have p1 : 0 ≤ c * e * K ^ 2 := by positivity
  have T1 : Atmost μ (fun z => c * e * (n z ^ 2 * ‖x z‖ ^ 2)) (c * e * K ^ 2) := field.const_mul ce
  have m1 : Measurable fun z => c * e * (n z ^ 2 * ‖x z‖ ^ 2) := ((mn.pow_const 2).mul (mnx.pow_const 2)).const_mul _
  have m2 : Measurable fun z => n z ^ 2 * ‖acts h (own (x z))‖ := (mn.pow_const 2).mul mα
  have m3 : Measurable fun z => n z * ‖acts h (own (x z))‖ := mn.mul mα
  have S12 : Atmost μ (fun z => c * e * (n z ^ 2 * ‖x z‖ ^ 2) + n z ^ 2 * ‖acts h (own (x z))‖) (c * e * K ^ 2 + √(2 * ‖h‖ * M) * √a) := T1.add N2 m1 p1 p2
  have S123 : Atmost μ (fun z => c * e * (n z ^ 2 * ‖x z‖ ^ 2) + n z ^ 2 * ‖acts h (own (x z))‖ + n z * ‖acts h (own (x z))‖) (c * e * K ^ 2 + √(2 * ‖h‖ * M) * √a + √(2 * ‖h‖ * K ^ 2) * √a) := S12.add N3 (m1.add m2) (add_nonneg p1 p2) p3
  have tot := S123.add N4 ((m1.add m2).add m3) (add_nonneg (add_nonneg p1 p2) p3) p4
  refine ((tot.const_mul (inv_nonneg.mpr c0.le)).weaken (le_of_eq ?_)).mono fun z => ?_
  · field_simp
    ring
  · have k := answer_point ans (inD z) (n0 z) (force z) (x z)
    have g : ‖acts (F z) (own (x z))‖ ≤ ‖acts (h + F z) (own (x z))‖ + ‖acts h (own (x z))‖ := by
      have e : acts (F z) (own (x z)) = acts (h + F z) (own (x z)) - acts h (own (x z)) := by rw [acts_plus]; abel
      rw [e]
      exact norm_sub_le _ _
    have g' := mul_le_mul_of_nonneg_left g (n0 z)
    refine (le_inv_mul_iff₀ c0).mpr ?_
    linarith

/-- **The strength of the light on the body, with the field capped at the size one.** `(n z)⁻¹ ^ 2 * ‖F z (x z)‖ ^ 2` is the square of what a field of the size one does to the state, with the weight of the body. It counts with the factor `min 1 (n z)`. The bound is `e` plus a multiple of the means `a` and `b` of the two commutators, without a root. -/
theorem capped_le (mx : StronglyMeasurable x) (n0 : ∀ z, 0 ≤ n z) (force : ∀ z, ‖F z‖ ≤ d * n z) (inD : ∀ z, F z ∈ D) (ans : Answer h D d c e) (c0 : 0 < c) (e0 : 0 ≤ e) (weight : Atmost μ (fun z => ‖x z‖ ^ 2) 1)
    (a0 : 0 ≤ a) (Hh : Atmost μ (fun z => ‖acts h (own (x z))‖) a) (b0 : 0 ≤ b) (HF : Atmost μ (fun z => ‖acts (h + F z) (own (x z))‖) b) :
    Atmost μ (fun z => min 1 (n z) * ((n z)⁻¹ ^ 2 * ‖F z (x z)‖ ^ 2)) (e + (2 * a + b) / c) := by
  have mnx : Measurable fun z => ‖x z‖ := mx.norm.measurable
  have mα := energy_meas h mx
  have ce : 0 ≤ c * e := mul_nonneg c0.le e0
  have T1 : Atmost μ (fun z => c * e * ‖x z‖ ^ 2) (c * e * 1) := weight.const_mul ce
  have T2 : Atmost μ (fun z => 2 * ‖acts h (own (x z))‖) (2 * a) := Hh.const_mul zero_le_two
  have m1 : Measurable fun z => c * e * ‖x z‖ ^ 2 := (mnx.pow_const 2).const_mul _
  have S12 : Atmost μ (fun z => c * e * ‖x z‖ ^ 2 + 2 * ‖acts h (own (x z))‖) (c * e * 1 + 2 * a) := T1.add T2 m1 (by positivity) (by positivity)
  have tot := S12.add HF (m1.add (mα.const_mul 2)) (by positivity) b0
  refine ((tot.const_mul (inv_nonneg.mpr c0.le)).weaken (le_of_eq ?_)).mono fun z => ?_
  · field_simp
    ring
  · have k := answer_capped ans (inD z) (n0 z) (force z) (x z)
    have g : ‖acts (F z) (own (x z))‖ ≤ ‖acts (h + F z) (own (x z))‖ + ‖acts h (own (x z))‖ := by
      have e : acts (F z) (own (x z)) = acts (h + F z) (own (x z)) - acts h (own (x z)) := by rw [acts_plus]; abel
      rw [e]
      exact norm_sub_le _ _
    have cap : min 1 (n z) * (c * e * ‖x z‖ ^ 2) ≤ c * e * ‖x z‖ ^ 2 := mul_le_of_le_one_left (by positivity) (min_le_left _ _)
    have e3 : c * (min 1 (n z) * ((n z)⁻¹ ^ 2 * ‖F z (x z)‖ ^ 2 - e * ‖x z‖ ^ 2)) = c * (min 1 (n z) * ((n z)⁻¹ ^ 2 * ‖F z (x z)‖ ^ 2)) - min 1 (n z) * (c * e * ‖x z‖ ^ 2) := by ring
    rw [e3] at k
    refine (le_inv_mul_iff₀ c0).mpr ?_
    linarith

end means

#print axioms own_zero
#print axioms acts_zero
#print axioms acts_num
#print axioms acts_unit
#print axioms pushed_scaled
#print axioms pushed_le_acts
#print axioms answer_point
#print axioms answer_first
#print axioms answer_capped
#print axioms energy_meas
#print axioms force_meas
#print axioms energy_small
#print axioms field_energy
#print axioms strength_le
#print axioms force_le
#print axioms capped_le
end Answered
