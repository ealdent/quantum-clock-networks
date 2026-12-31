import Bodycourse

/- **A body that hardly changes along the course of the light commutes nearly with its energy and with the force.** `gone τ x u z` says how much the state of the body has changed after the time `u` on the course that begins at `z`. Suppose its mean is at most `y` at all times up to `T`. Then the mean of the commutator of the energy `h` with the state is small (`calm_energy`), and so is the mean of the commutator of `h` plus the force (`calm_force`). The bounds contain the mean square of the field, the mean square of its sum over the time, and how fast it changes. They do not contain the number of the waves. -/
namespace Drifting
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open Friedmann (step step_at)
open Standstill (acts)
open Courses Meanbound Bodycourse

variable {Ω : Type*} [MeasurableSpace Ω] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **How much the state of the body has changed** after the time `u` on the course that begins at `z`. -/
noncomputable def gone (τ : ℝ → Ω → Ω) (x : Ω → W) (u : ℝ) (z : Ω) : ℝ := ‖own (x (τ u z)) - own (x z)‖

omit [MeasurableSpace Ω] [CompleteSpace W] in
theorem gone_small (τ : ℝ → Ω → Ω) (x : Ω → W) (u : ℝ) (z : Ω) : gone τ x u z ≤ ‖x (τ u z)‖ ^ 2 + ‖x z‖ ^ 2 := (norm_sub_le _ _).trans (add_le_add (own_small _) (own_small _))

/-- **What is known about the light and its force on the body.** `n z` is the size of the field of the light `z`, and the force is at most `d` times this size. `K ^ 2` bounds the mean square of the field at each time `u` up to `T`, with the weight of the body at the time zero. The first four lines say that all functions can be measured. -/
structure Seen (μ : Measure Ω) (τ : ℝ → Ω → Ω) (F : Ω → W →L[ℂ] W) (x r : Ω → W) (n : Ω → ℝ) (d K T : ℝ) : Prop where
  flow : Measurable fun p : ℝ × Ω => τ p.1 p.2
  state : StronglyMeasurable x
  remainder : StronglyMeasurable r
  forces : StronglyMeasurable F
  size : Measurable n
  pos : ∀ z, 0 ≤ n z
  force : ∀ z, ‖F z‖ ≤ d * n z
  field : ∀ u, 0 ≤ u → u ≤ T → Atmost μ (fun z => n (τ u z) ^ 2 * ‖x z‖ ^ 2) (K ^ 2)
  d0 : 0 ≤ d
  K0 : 0 ≤ K

/-- The bound for the mean rate at which the body leaves its state. -/
noncomputable def rate (hn d K y g : ℝ) : ℝ := 2 * hn * y + 2 * d * (√2 * K * √y) + 2 * g

theorem rate_pos {hn d K y g : ℝ} (hn0 : 0 ≤ hn) (d0 : 0 ≤ d) (K0 : 0 ≤ K) (y0 : 0 ≤ y) (g0 : 0 ≤ g) : 0 ≤ rate hn d K y g := by
  unfold rate; positivity

omit [CompleteSpace W] in
theorem acts_sub (A B X : W →L[ℂ] W) : acts (A - B) X = acts A X - acts B X := by
  simp only [acts, sub_mul, mul_sub]; abel

omit [CompleteSpace W] in
theorem acts_plus (A B X : W →L[ℂ] W) : acts (A + B) X = acts A X + acts B X := by
  simp only [acts, add_mul, mul_add]; abel

omit [CompleteSpace W] in
theorem acts_real (t : ℝ) (A X : W →L[ℂ] W) : acts (t • A) X = t • acts A X := by
  simp only [acts, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- **One course.** The state of the body is compared with the operator `Ψ`, which has the rate `Ψ'`. `N u` bounds what `Ψ'` leaves of the energy and the force. -/
theorem drift {μ : Measure Ω} {τ : ℝ → Ω → Ω} {R : ℝ → W ≃ₗᵢ[ℂ] W} {F : Ω → W →L[ℂ] W} {x r : Ω → W} {E g : ℝ} {h : W →L[ℂ] W} (C : Course μ τ R F x r E g) (law : Law R h) (self : adjoint h = h) {n : Ω → ℝ} {d : ℝ} (force : ∀ z, ‖F z‖ ≤ d * n z) (z : Ω) {Ψ Ψ' : ℝ → W →L[ℂ] W} (hΨ : ∀ u, HasDerivAt Ψ (Ψ' u) u) {N : ℝ → ℝ} (hN : ∀ u, ‖h + F (τ u z) - Ψ' u‖ ≤ N u) {s : ℝ} (s0 : 0 ≤ s) :
    ENNReal.ofReal ‖own (x (τ s z)) - own (x z) + Complex.I • acts (Ψ s - Ψ 0) (own (x z))‖ ≤ ∫⁻ u in Set.Icc 0 s, ENNReal.ofReal (2 * (‖h‖ + d * n (τ u z)) * gone τ x u z + 2 * N u * ‖x z‖ ^ 2 + 2 * (‖x (τ u z)‖ * ‖r (τ u z)‖)) := by
  let G : ℝ → W →L[ℂ] W := fun u => own (x (τ u z)) + Complex.I • (Ψ u * own (x z) - own (x z) * Ψ u)
  let G' : ℝ → W →L[ℂ] W := fun u => (-Complex.I • acts (h + F (τ u z)) (own (x (τ u z))) + (Complex.I • step (r (τ u z)) (x (τ u z)) - Complex.I • step (x (τ u z)) (r (τ u z)))) + Complex.I • (Ψ' u * own (x z) - own (x z) * Ψ' u)
  have dG : ∀ u, HasDerivAt G (G' u) u := fun u => (own_moves C law self z u).add ((((hΨ u).mul_const (own (x z))).sub ((hΨ u).const_mul (own (x z)))).const_smul Complex.I)
  have le : ∀ u, ‖G' u‖ ≤ 2 * (‖h‖ + d * n (τ u z)) * gone τ x u z + 2 * N u * ‖x z‖ ^ 2 + 2 * (‖x (τ u z)‖ * ‖r (τ u z)‖) := fun u => by
    have e : G' u = -Complex.I • acts (h + F (τ u z)) (own (x (τ u z)) - own (x z)) + -Complex.I • acts (h + F (τ u z) - Ψ' u) (own (x z)) + (Complex.I • step (r (τ u z)) (x (τ u z)) - Complex.I • step (x (τ u z)) (r (τ u z))) := by
      simp only [G', acts, mul_sub, sub_mul, add_mul, mul_add, smul_sub, smul_add, neg_smul]
      abel
    have one : ‖-Complex.I‖ = 1 := by rw [norm_neg, Complex.norm_I]
    have a1 : ‖-Complex.I • acts (h + F (τ u z)) (own (x (τ u z)) - own (x z))‖ ≤ 2 * (‖h‖ + d * n (τ u z)) * gone τ x u z := by
      rw [norm_smul, one, one_mul]
      refine (acts_small _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_left (force _) _)) zero_le_two) (norm_nonneg _))
    have a2 : ‖-Complex.I • acts (h + F (τ u z) - Ψ' u) (own (x z))‖ ≤ 2 * N u * ‖x z‖ ^ 2 := by
      rw [norm_smul, one, one_mul]
      exact (acts_small _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hN u) zero_le_two) (own_small _) (norm_nonneg _) (mul_nonneg zero_le_two ((norm_nonneg _).trans (hN u))))
    have a3 : ‖Complex.I • step (r (τ u z)) (x (τ u z)) - Complex.I • step (x (τ u z)) (r (τ u z))‖ ≤ 2 * (‖x (τ u z)‖ * ‖r (τ u z)‖) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
      have b1 := step_small (r (τ u z)) (x (τ u z))
      have b2 := step_small (x (τ u z)) (r (τ u z))
      linarith
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add a1 a2)) a3)
  have k := grow s0 dG le
  have e : G s - G 0 = own (x (τ s z)) - own (x z) + Complex.I • acts (Ψ s - Ψ 0) (own (x z)) := by
    simp only [G, C.start, acts, sub_mul, mul_sub, smul_sub]
    abel
  rwa [e] at k

/-- A function of time and light, at one time. -/
theorem slice {α : Type*} [MeasurableSpace α] {f : ℝ × Ω → α} (m : Measurable f) (u : ℝ) : Measurable fun z => f (u, z) := m.comp measurable_prodMk_left

section means
variable {μ : Measure Ω} {τ : ℝ → Ω → Ω} {R : ℝ → W ≃ₗᵢ[ℂ] W} {F : Ω → W →L[ℂ] W} {x r : Ω → W} {E g : ℝ} {h : W →L[ℂ] W} {n : Ω → ℝ} {d K T y : ℝ}

omit [CompleteSpace W] in
theorem gone_meas (S : Seen μ τ F x r n d K T) : Measurable fun p : ℝ × Ω => gone τ x p.1 p.2 :=
  (((own_flows.comp_stronglyMeasurable (S.state.comp_measurable S.flow)).sub (own_flows.comp_stronglyMeasurable (S.state.comp_measurable measurable_snd))).norm).measurable

/-- The whole weight of the body is one. -/
theorem weight (C : Course μ τ R F x r E g) : Atmost μ (fun z => ‖x z‖ ^ 2) 1 :=
  atmost_of_integral ((memLp_two_iff_integrable_sq_norm C.inside.1).mp C.inside) (fun z => by positivity) C.whole.le

/-- The mean of the state times the rest is at most `g`. -/
theorem rest_mean (C : Course μ τ R F x r E g) (S : Seen μ τ F x r n d K T) (g0 : 0 ≤ g) (u : ℝ) : Atmost μ (fun z => ‖x (τ u z)‖ * ‖r (τ u z)‖) g := by
  have small : Atmost μ (fun z => ‖r z‖ ^ 2) (g ^ 2) := atmost_of_integral ((memLp_two_iff_integrable_sq_norm C.small.1).mp C.small) (fun z => by positivity) C.rest
  have base := (cs S.state.norm.measurable S.remainder.norm.measurable (fun z => norm_nonneg _) (fun z => norm_nonneg _) (weight C) small).weaken (le_of_eq (by rw [Real.sqrt_one, one_mul, Real.sqrt_sq g0]))
  exact (Atmost.comp (f := fun z => ‖x z‖ * ‖r z‖) (C.keeps u) (S.state.norm.measurable.mul S.remainder.norm.measurable)).mpr base

/-- The mean of the field times the change of the state. -/
theorem field_gone (C : Course μ τ R F x r E g) (S : Seen μ τ F x r n d K T) (still : ∀ u, 0 ≤ u → u ≤ T → Atmost μ (gone τ x u) y) {u : ℝ} (u0 : 0 ≤ u) (uT : u ≤ T) : Atmost μ (fun z => n (τ u z) * gone τ x u z) (√2 * K * √y) := by
  have K0 := S.K0
  have gz : ∀ z, 0 ≤ gone τ x u z := fun z => norm_nonneg _
  have mτ : Measurable fun z => τ u z := slice S.flow u
  have mg : Measurable fun z => gone τ x u z := slice (gone_meas S) u
  have mn : Measurable fun z => n (τ u z) := S.size.comp mτ
  have mx : Measurable fun z => ‖x z‖ := S.state.norm.measurable
  have mxu : Measurable fun z => ‖x (τ u z)‖ := (S.state.comp_measurable mτ).norm.measurable
  have at0 : Atmost μ (fun z => n z ^ 2 * ‖x z‖ ^ 2) (K ^ 2) := by
    have k := S.field 0 le_rfl (u0.trans uT)
    simpa only [C.start] using k
  have moved : Atmost μ (fun z => n (τ u z) ^ 2 * ‖x (τ u z)‖ ^ 2) (K ^ 2) := (Atmost.comp (f := fun z => n z ^ 2 * ‖x z‖ ^ 2) (C.keeps u) ((S.size.pow_const 2).mul (mx.pow_const 2))).mpr at0
  have both : Atmost μ (fun z => n (τ u z) ^ 2 * ‖x (τ u z)‖ ^ 2 + n (τ u z) ^ 2 * ‖x z‖ ^ 2) (K ^ 2 + K ^ 2) := moved.add (S.field u u0 uT) ((mn.pow_const 2).mul (mxu.pow_const 2)) (sq_nonneg K) (sq_nonneg K)
  have hf : Atmost μ (fun z => (n (τ u z) * √(gone τ x u z)) ^ 2) (K ^ 2 + K ^ 2) := both.mono fun z => by
    rw [mul_pow, Real.sq_sqrt (gz z), ← mul_add]
    exact mul_le_mul_of_nonneg_left (gone_small τ x u z) (by positivity)
  have hg : Atmost μ (fun z => √(gone τ x u z) ^ 2) y := (still u u0 uT).mono fun z => by rw [Real.sq_sqrt (gz z)]
  have k := cs (mn.mul mg.sqrt) mg.sqrt (fun z => mul_nonneg (S.pos _) (Real.sqrt_nonneg _)) (fun z => Real.sqrt_nonneg _) hf hg
  refine (k.weaken (le_of_eq ?_)).mono fun z => by rw [mul_assoc, Real.mul_self_sqrt (gz z)]
  rw [← two_mul, Real.sqrt_mul zero_le_two, Real.sqrt_sq K0]

/-- **All courses together.** The mean of what `drift` bounds. -/
theorem drifts [SFinite μ] (C : Course μ τ R F x r E g) (law : Law R h) (self : adjoint h = h) (S : Seen μ τ F x r n d K T) (g0 : 0 ≤ g) (y0 : 0 ≤ y) (still : ∀ u, 0 ≤ u → u ≤ T → Atmost μ (gone τ x u) y)
    {Ψ Ψ' : ℝ → Ω → W →L[ℂ] W} (hΨ : ∀ z u, HasDerivAt (fun u => Ψ u z) (Ψ' u z) u) {N : ℝ → Ω → ℝ} (hN : ∀ u z, ‖h + F (τ u z) - Ψ' u z‖ ≤ N u z) (mN : Measurable fun p : ℝ × Ω => N p.1 p.2) {s ν : ℝ} (s0 : 0 ≤ s) (sT : s ≤ T) (bN : ∀ u, 0 ≤ u → u ≤ s → Atmost μ (fun z => N u z * ‖x z‖ ^ 2) ν) (ν0 : 0 ≤ ν) :
    Atmost μ (fun z => ‖own (x (τ s z)) - own (x z) + Complex.I • acts (Ψ s z - Ψ 0 z) (own (x z))‖) (s * (rate ‖h‖ d K y g + 2 * ν)) := by
  have d0 := S.d0
  have K0 := S.K0
  have hn0 := norm_nonneg h
  have mτ : Measurable fun p : ℝ × Ω => τ p.1 p.2 := S.flow
  have mg := gone_meas S
  have mn : Measurable fun p : ℝ × Ω => n (τ p.1 p.2) := S.size.comp mτ
  have mx : Measurable fun p : ℝ × Ω => ‖x p.2‖ := S.state.norm.measurable.comp measurable_snd
  have mxu : Measurable fun p : ℝ × Ω => ‖x (τ p.1 p.2)‖ := (S.state.comp_measurable mτ).norm.measurable
  have mru : Measurable fun p : ℝ × Ω => ‖r (τ p.1 p.2)‖ := (S.remainder.comp_measurable mτ).norm.measurable
  have m1 : Measurable fun p : ℝ × Ω => 2 * ‖h‖ * gone τ x p.1 p.2 := mg.const_mul _
  have m2 : Measurable fun p : ℝ × Ω => 2 * d * (n (τ p.1 p.2) * gone τ x p.1 p.2) := (mn.mul mg).const_mul _
  have m3 : Measurable fun p : ℝ × Ω => 2 * (N p.1 p.2 * ‖x p.2‖ ^ 2) := (mN.mul (mx.pow_const 2)).const_mul _
  have m4 : Measurable fun p : ℝ × Ω => 2 * (‖x (τ p.1 p.2)‖ * ‖r (τ p.1 p.2)‖) := (mxu.mul mru).const_mul _
  have mb : Measurable fun p : ℝ × Ω => 2 * ‖h‖ * gone τ x p.1 p.2 + 2 * d * (n (τ p.1 p.2) * gone τ x p.1 p.2) + 2 * (N p.1 p.2 * ‖x p.2‖ ^ 2) + 2 * (‖x (τ p.1 p.2)‖ * ‖r (τ p.1 p.2)‖) := ((m1.add m2).add m3).add m4
  refine over_time (b := fun u z => 2 * ‖h‖ * gone τ x u z + 2 * d * (n (τ u z) * gone τ x u z) + 2 * (N u z * ‖x z‖ ^ 2) + 2 * (‖x (τ u z)‖ * ‖r (τ u z)‖)) s0 mb (fun u hu => ?_) fun z => ?_
  · have s1 : Measurable fun z => 2 * ‖h‖ * gone τ x u z := slice m1 u
    have s2 : Measurable fun z => 2 * d * (n (τ u z) * gone τ x u z) := slice m2 u
    have s3 : Measurable fun z => 2 * (N u z * ‖x z‖ ^ 2) := slice m3 u
    have p1 : 0 ≤ 2 * ‖h‖ * y := by positivity
    have p2 : 0 ≤ 2 * d * (√2 * K * √y) := by positivity
    have p3 : 0 ≤ 2 * ν := by positivity
    have p4 : 0 ≤ 2 * g := by positivity
    have A1 : Atmost μ (fun z => 2 * ‖h‖ * gone τ x u z) (2 * ‖h‖ * y) := (still u hu.1 (hu.2.trans sT)).const_mul (by positivity)
    have A2 : Atmost μ (fun z => 2 * d * (n (τ u z) * gone τ x u z)) (2 * d * (√2 * K * √y)) := (field_gone C S still hu.1 (hu.2.trans sT)).const_mul (by positivity)
    have A3 : Atmost μ (fun z => 2 * (N u z * ‖x z‖ ^ 2)) (2 * ν) := (bN u hu.1 hu.2).const_mul zero_le_two
    have A4 : Atmost μ (fun z => 2 * (‖x (τ u z)‖ * ‖r (τ u z)‖)) (2 * g) := (rest_mean C S g0 u).const_mul zero_le_two
    have A12 : Atmost μ (fun z => 2 * ‖h‖ * gone τ x u z + 2 * d * (n (τ u z) * gone τ x u z)) (2 * ‖h‖ * y + 2 * d * (√2 * K * √y)) := A1.add A2 s1 p1 p2
    have A123 : Atmost μ (fun z => 2 * ‖h‖ * gone τ x u z + 2 * d * (n (τ u z) * gone τ x u z) + 2 * (N u z * ‖x z‖ ^ 2)) (2 * ‖h‖ * y + 2 * d * (√2 * K * √y) + 2 * ν) := A12.add A3 (s1.add s2) (add_nonneg p1 p2) p3
    have tot := A123.add A4 ((s1.add s2).add s3) (add_nonneg (add_nonneg p1 p2) p3) p4
    exact tot.weaken (le_of_eq (by unfold rate; ring))
  · refine (drift C law self S.force z (hΨ z) (fun u => hN u z) s0).trans (lintegral_mono fun u => ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    ring

end means

#print axioms gone_small
#print axioms rate_pos
#print axioms acts_sub
#print axioms acts_plus
#print axioms acts_real
#print axioms drift
#print axioms slice
#print axioms gone_meas
#print axioms weight
#print axioms rest_mean
#print axioms field_gone
#print axioms drifts
end Drifting
