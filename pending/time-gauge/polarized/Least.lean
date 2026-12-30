import Fleet

/- **The geometry away from the axis as a least value.** On the axis the metric is a matrix `M t` for each instant. The metric at an event at the distance `ρ` from the axis and at the time `τ` follows from its values on the axis at the instants `τ + ρ cos θ`. This file gives a rule for this which only uses averages of `M`, and no products of it. A trial assigns to each point of the unit disc a vector. It is analytic, and at the middle it has the value `v`. The length of the trial, measured with `M (τ + ρ cos θ)` at the point `e^{iθ}` and averaged over the circle, has a least value. This least value is the length of `v` in the metric at the event. The proof here needs that the metric on the circle splits into a constant matrix and an analytic one. -/
namespace Least
open MeasureTheory Filter Topology
open scoped ComplexConjugate Real

/-- The average over the angle. -/
noncomputable def around : Measure ℝ := ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Set.Ioc 0 (2 * π))

/-- The point of the unit circle at the angle `θ`. -/
noncomputable def rim (θ : ℝ) : ℂ := circleMap 0 1 θ

/-- A function that is analytic inside the unit disc and continuous up to the edge. -/
def Good (f : ℂ → ℂ) : Prop := DiffContOnCl ℂ f (Metric.ball 0 1)

instance : IsProbabilityMeasure around := ⟨by
  rw [around, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), sub_zero, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]⟩

theorem around_integral (f : ℝ → ℂ) : ∫ θ, f θ ∂around = ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ := by
  rw [around, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), intervalIntegral.integral_of_le (by positivity), Complex.real_smul]
  push_cast
  rfl

theorem around_small : around ≪ volume := (Measure.smul_absolutelyContinuous).trans Measure.absolutelyContinuous_restrict

theorem rim_continuous : Continuous rim := continuous_circleMap 0 1

theorem rim_exp (θ : ℝ) : rim θ = Complex.exp (θ * Complex.I) := by simp [rim, circleMap]

theorem rim_conj (θ : ℝ) : rim θ * conj (rim θ) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, rim, norm_circleMap_zero]
  simp

theorem rim_mem (θ : ℝ) : rim θ ∈ Metric.closedBall (0 : ℂ) 1 := circleMap_mem_closedBall 0 zero_le_one θ

/-- The two halves of a cosine. -/
theorem rim_cos (θ : ℝ) : rim θ + conj (rim θ) = 2 * Real.cos θ := by
  rw [Complex.add_conj, rim_exp, Complex.exp_ofReal_mul_I_re]
  push_cast
  ring

theorem Good.continuous {f : ℂ → ℂ} (h : Good f) : Continuous fun θ => f (rim θ) := h.continuousOn_ball.comp_continuous rim_continuous rim_mem

/-- A continuous function of the angle has an average. -/
theorem averaged {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (h : Continuous f) : Integrable f around := by
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  exact (h.integrableOn_Icc (a := 0) (b := 2 * π)).mono_set Set.Ioc_subset_Icc_self

/-- **The average over the circle is the value in the middle.** -/
theorem middle {f : ℂ → ℂ} (h : Good f) : ∫ θ, f (rim θ) ∂around = f 0 := by
  have c := h.circleIntegral_sub_inv_smul (Metric.mem_ball_self one_pos)
  rw [circleIntegral] at c
  have e : ∀ θ : ℝ, deriv (circleMap (0 : ℂ) 1) θ • ((circleMap (0 : ℂ) 1 θ - 0)⁻¹ • f (circleMap 0 1 θ)) = Complex.I * f (rim θ) := fun θ => by
    have n : circleMap (0 : ℂ) 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
    rw [deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul, rim]
    field_simp
  simp only [e] at c
  rw [intervalIntegral.integral_const_mul, smul_eq_mul] at c
  have c' : ∫ θ in (0 : ℝ)..2 * π, f (rim θ) = 2 * π * f 0 := mul_left_cancel₀ Complex.I_ne_zero (c.trans (by ring))
  rw [around_integral, c']
  push_cast
  field_simp

theorem Good.add {f g : ℂ → ℂ} (hf : Good f) (hg : Good g) : Good fun z => f z + g z := DiffContOnCl.add hf hg
theorem Good.const (c : ℂ) : Good fun _ => c := diffContOnCl_const
theorem Good.mul {f g : ℂ → ℂ} (hf : Good f) (hg : Good g) : Good fun z => f z * g z := DiffContOnCl.smul hf hg
theorem Good.sum {κ : Type*} {s : Finset κ} {f : κ → ℂ → ℂ} (h : ∀ i ∈ s, Good (f i)) : Good fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem Good.exp {f : ℂ → ℂ} (h : Good f) : Good fun z => Complex.exp (f z) := Complex.differentiable_exp.comp_diffContOnCl h

variable {ι : Type*} [Fintype ι]

/-- The square of the length of a vector in a metric. -/
noncomputable def form (g : ι → ι → ℂ) (u : ι → ℂ) : ℂ := ∑ a, ∑ b, conj (u a) * g a b * u b

theorem form_continuous (g : ι → ι → ℂ) : Continuous (form g) := by
  unfold form
  exact continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ((Complex.continuous_conj.comp (continuous_apply a)).mul continuous_const).mul (continuous_apply b)

/-- **The average length of an analytic function is the length in the middle and the average length of the rest.** -/
theorem rest (g : ι → ι → ℂ) {q : ℂ → ι → ℂ} (hq : ∀ a, Good fun z => q z a) :
    ∫ θ, form g (q (rim θ)) ∂around = form g (q 0) + ∫ θ, form g (q (rim θ) - q 0) ∂around := by
  have cq : Continuous fun θ => q (rim θ) := continuous_pi fun a => (hq a).continuous
  have e : ∀ θ, form g (q (rim θ)) - form g (q (rim θ) - q 0) = ∑ a, ∑ b, (conj (q (rim θ) a) * (g a b * q 0 b) + conj (q 0 a) * g a b * q (rim θ) b - conj (q 0 a) * g a b * q 0 b) := fun θ => by
    simp only [form, ← Finset.sum_sub_distrib, Pi.sub_apply, map_sub]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have m : ∀ a, ∫ θ, q (rim θ) a ∂around = q 0 a := fun a => middle (hq a)
  have m' : ∀ a, ∫ θ, conj (q (rim θ) a) ∂around = conj (q 0 a) := fun a => by rw [integral_conj, m]
  have i1 := averaged ((form_continuous g).comp cq)
  have i2 := averaged ((form_continuous g).comp (cq.sub continuous_const) : Continuous fun θ => form g (q (rim θ) - q 0))
  have ca : ∀ a, Continuous fun θ => q (rim θ) a := fun a => (hq a).continuous
  have cj : ∀ a, Continuous fun θ => conj (q (rim θ) a) := fun a => Complex.continuous_conj.comp (ca a)
  have d := integral_sub i1 i2
  simp only [Function.comp_def, e] at d
  rw [← sub_eq_iff_eq_add, ← d]
  have t : ∀ a b, Integrable (fun θ => conj (q (rim θ) a) * (g a b * q 0 b) + conj (q 0 a) * g a b * q (rim θ) b - conj (q 0 a) * g a b * q 0 b) around := fun a b => averaged ((((cj a).mul continuous_const).add (continuous_const.mul (ca b))).sub continuous_const)
  rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => t a b, form]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finset_sum _ fun b _ => t a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  have j1 : Integrable (fun θ => conj (q (rim θ) a) * (g a b * q 0 b)) around := averaged ((cj a).mul continuous_const)
  have j2 : Integrable (fun θ => conj (q 0 a) * g a b * q (rim θ) b) around := averaged (continuous_const.mul (ca b))
  have j3 : Integrable (fun θ => conj (q (rim θ) a) * (g a b * q 0 b) + conj (q 0 a) * g a b * q (rim θ) b) around := j1.add j2
  rw [integral_sub j3 (integrable_const _), integral_add j1 j2, integral_mul_const, integral_const_mul, m, m', integral_const]
  simp
  ring

/-- The trials: analytic, with the value `v` in the middle. -/
structure Trial (p : ℂ → ι → ℂ) (v : ι → ℂ) : Prop where
  good : ∀ a, Good fun z => p z a
  start : p 0 = v

/-- The metric on the circle splits into a constant matrix `g` and an analytic matrix `Y`, which is the unit matrix in the middle and has the analytic inverse `X`. -/
structure Split (M : ℝ → ι → ι → ℂ) (g : ι → ι → ℂ) (Y X : ℂ → ι → ι → ℂ) : Prop where
  splits : ∀ θ a b, M θ a b = ∑ c, ∑ d, conj (Y (rim θ) c a) * g c d * Y (rim θ) d b
  good : ∀ a b, Good fun z => Y z a b
  back : ∀ a b, Good fun z => X z a b
  start : ∀ u : ι → ℂ, (fun a => ∑ b, Y 0 a b * u b) = u
  start' : ∀ u : ι → ℂ, (fun a => ∑ b, X 0 a b * u b) = u
  inverse : ∀ θ (u : ι → ℂ), (fun a => ∑ b, Y (rim θ) a b * ∑ c, X (rim θ) b c * u c) = u

theorem Split.form {M : ℝ → ι → ι → ℂ} {g : ι → ι → ℂ} {Y X : ℂ → ι → ι → ℂ} (h : Split M g Y X) (θ : ℝ) (u : ι → ℂ) : form (M θ) u = form g fun a => ∑ b, Y (rim θ) a b * u b := by
  simp only [Least.form, h.splits, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  calc _ = ∑ a, ∑ c, ∑ b, ∑ d, conj (u a) * (conj (Y (rim θ) c a) * g c d * Y (rim θ) d b) * u b := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, conj (u a) * (conj (Y (rim θ) c a) * g c d * Y (rim θ) d b) * u b := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, conj (u a) * (conj (Y (rim θ) c a) * g c d * Y (rim θ) d b) * u b := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, conj (u a) * (conj (Y (rim θ) c a) * g c d * Y (rim θ) d b) * u b := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ b, ∑ a, conj (u a) * (conj (Y (rim θ) c a) * g c d * Y (rim θ) d b) * u b := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- The best trial is the inverse of the analytic matrix, applied to `v`. -/
noncomputable def best (X : ℂ → ι → ι → ℂ) (v : ι → ℂ) (z : ℂ) (a : ι) : ℂ := ∑ b, X z a b * v b

theorem best_trial {M : ℝ → ι → ι → ℂ} {g : ι → ι → ℂ} {Y X : ℂ → ι → ι → ℂ} (h : Split M g Y X) (v : ι → ℂ) : Trial (best X v) v := ⟨fun a => Good.sum fun b _ => (h.back a b).mul (Good.const _), h.start' v⟩

/-- **The best trial gives the length in the metric `g`.** -/
theorem reached {M : ℝ → ι → ι → ℂ} {g : ι → ι → ℂ} {Y X : ℂ → ι → ι → ℂ} (h : Split M g Y X) (v : ι → ℂ) : ∫ θ, Least.form (M θ) (best X v (rim θ)) ∂around = Least.form g v := by
  simp only [h.form, best, h.inverse]
  simp

/-- **The least value.** Among all trials with the value `v` in the middle, the average length has a least value. It is reached, and it is the length of `v` in the metric `g`. -/
theorem least {M : ℝ → ι → ι → ℂ} {g : ι → ι → ℂ} {Y X : ℂ → ι → ι → ℂ} (h : Split M g Y X) (pos : ∀ u, 0 ≤ (Least.form g u).re) (v : ι → ℂ) :
    IsLeast {s : ℝ | ∃ p, Trial p v ∧ s = (∫ θ, Least.form (M θ) (p (rim θ)) ∂around).re} (Least.form g v).re := by
  constructor
  · exact ⟨best X v, best_trial h v, by rw [reached h v]⟩
  · rintro s ⟨p, hp, rfl⟩
    have gq : ∀ a, Good fun z => ∑ b, Y z a b * p z b := fun a => Good.sum fun b _ => (h.good a b).mul (hp.good b)
    have r := rest g (q := fun z a => ∑ b, Y z a b * p z b) gq
    beta_reduce at r
    simp only [h.form]
    rw [r, Complex.add_re]
    have st : (fun a => ∑ b, Y 0 a b * p 0 b) = v := by rw [h.start, hp.start]
    rw [st]
    have cq : Continuous fun θ => (fun a => ∑ b, Y (rim θ) a b * p (rim θ) b) := continuous_pi fun a => (gq a).continuous
    have i := averaged ((form_continuous g).comp (cq.sub continuous_const) : Continuous fun θ => Least.form g ((fun a => ∑ b, Y (rim θ) a b * p (rim θ) b) - v))
    have re := integral_re i
    simp only [RCLike.re_to_complex, Function.comp_def] at re
    rw [← re]
    exact le_add_of_nonneg_right (integral_nonneg fun θ => pos _)

#print axioms around_integral
#print axioms around_small
#print axioms rim_continuous
#print axioms rim_exp
#print axioms rim_conj
#print axioms rim_mem
#print axioms rim_cos
#print axioms Good.continuous
#print axioms averaged
#print axioms middle
#print axioms Good.add
#print axioms Good.const
#print axioms Good.mul
#print axioms Good.sum
#print axioms Good.exp
#print axioms form_continuous
#print axioms rest
#print axioms Split.form
#print axioms best_trial
#print axioms reached
#print axioms least
end Least
