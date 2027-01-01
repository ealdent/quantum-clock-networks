import Parted

/- **Einstein's equations from the least value.** Let the metric on the axis be any matrix that depends smoothly on the time. The metric at an event is the least value of its averages over the circle around the event. This file proves that the least value obeys Einstein's equations for the metric, for both polarizations, whenever the splitting on the circle depends smoothly on the event. The first coefficient `K` of the analytic factor is a potential: `∂τ K = g⁻¹ ∂ρ g`, and `∂ρ K + K/ρ = g⁻¹ ∂τ g`. -/
namespace Obeys
open Least Parted
open Filter Topology MeasureTheory
open scoped ComplexConjugate Matrix

section first

/-- The first coefficient of an analytic function. -/
theorem coefficient {f : ℂ → ℂ} (h : Good f) : ∫ θ, conj (rim θ) * f (rim θ) ∂around = deriv f 0 := by
  rw [Complex.deriv_eq_smul_circleIntegral one_pos h, circleIntegral, around_integral, smul_eq_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have n : rim θ ≠ 0 := circleMap_ne_center one_ne_zero
  have c := rim_conj θ
  have c' : conj (rim θ) = (rim θ)⁻¹ := (eq_inv_of_mul_eq_one_right c)
  rw [deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul, c', show circleMap (0 : ℂ) 1 θ = rim θ from rfl, zpow_neg, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  have := Complex.I_ne_zero
  have p : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- The conjugate of an analytic function that is zero in the middle has no such coefficient. -/
theorem no_coefficient {f : ℂ → ℂ} (h : Good f) (f0 : f 0 = 0) : ∫ θ, conj (f (rim θ)) ∂around = 0 ∧ ∫ θ, conj (rim θ) * conj (f (rim θ)) ∂around = 0 := by
  constructor
  · rw [integral_conj, middle h, f0, map_zero]
  · have zg : Good fun z => z := differentiable_id.diffContOnCl
    have := middle (zg.mul h)
    simp only [← map_mul]
    rw [integral_conj, this, zero_mul, map_zero]

theorem no_rim : ∫ θ, conj (rim θ) ∂around = 0 := by
  have zg : Good fun z => z := differentiable_id.diffContOnCl
  rw [integral_conj, middle zg, map_zero]

theorem three {f g h : ℝ → ℂ} (hf : Integrable f around) (hg : Integrable g around) (hh : Integrable h around) : ∫ θ, (f θ + g θ + h θ) ∂around = ∫ θ, f θ ∂around + ∫ θ, g θ ∂around + ∫ θ, h θ ∂around := by
  have a := integral_add (hf.add hg) hh
  have b := integral_add hf hg
  simp only [Pi.add_apply] at a b
  rw [a, b]
end first

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The average of a matrix. -/
noncomputable def mean (F : ℝ → Matrix ι ι ℂ) : Matrix ι ι ℂ := fun a b => ∫ θ, F θ a b ∂around

/-- The matrix of the first coefficients. -/
noncomputable def head (D : ℂ → Matrix ι ι ℂ) : Matrix ι ι ℂ := fun a b => deriv (fun z => D z a b) 0

omit [DecidableEq ι] in
/-- One equation on the circle and its two averages. -/
theorem averages {m : ℝ → Matrix ι ι ℂ} {D : ℂ → Matrix ι ι ℂ} {g g' : Matrix ι ι ℂ} (h : ∀ θ, m θ = (D (rim θ))ᴴ * g + g' + g * D (rim θ)) (hD : ∀ a b, Good fun z => D z a b) (D0 : D 0 = 0) :
    mean m = g' ∧ mean (fun θ => conj (rim θ) • m θ) = g * head D := by
  have cD : ∀ a b, Continuous fun θ => D (rim θ) a b := fun a b => (hD a b).continuous
  have cc : ∀ a b, Continuous fun θ => conj (D (rim θ) a b) := fun a b => Complex.continuous_conj.comp (cD a b)
  have cz : Continuous fun θ => conj (rim θ) := Complex.continuous_conj.comp rim_continuous
  have z0 : ∀ a b, D 0 a b = 0 := fun a b => by rw [D0]; rfl
  have e : ∀ θ a b, m θ a b = ∑ d, conj (D (rim θ) d a) * g d b + g' a b + ∑ d, g a d * D (rim θ) d b := fun θ a b => by
    rw [h]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  constructor
  · ext a b
    simp only [mean, e]
    have i1 : Integrable (fun θ => ∑ d, conj (D (rim θ) d a) * g d b) around := averaged (continuous_finset_sum _ fun d _ => (cc d a).mul continuous_const)
    have i2 : Integrable (fun θ => ∑ d, g a d * D (rim θ) d b) around := averaged (continuous_finset_sum _ fun d _ => continuous_const.mul (cD d b))
    rw [three i1 (integrable_const _) i2, integral_finset_sum _ fun d _ => averaged ((cc d a).mul continuous_const), integral_finset_sum _ fun d _ => averaged (continuous_const.mul (cD d b))]
    simp only [integral_mul_const, integral_const_mul, (no_coefficient (hD _ _) (z0 _ _)).1, middle (hD _ _), z0]
    simp
  · ext a b
    simp only [mean, Matrix.smul_apply, smul_eq_mul, e, mul_add, Finset.mul_sum]
    have i1 : Integrable (fun θ => ∑ d, conj (rim θ) * (conj (D (rim θ) d a) * g d b)) around := averaged (continuous_finset_sum _ fun d _ => cz.mul ((cc d a).mul continuous_const))
    have i0 : Integrable (fun θ => conj (rim θ) * g' a b) around := averaged (cz.mul continuous_const)
    have i2 : Integrable (fun θ => ∑ d, conj (rim θ) * (g a d * D (rim θ) d b)) around := averaged (continuous_finset_sum _ fun d _ => cz.mul (continuous_const.mul (cD d b)))
    rw [three i1 i0 i2, integral_finset_sum _ fun d _ => averaged (cz.mul ((cc d a).mul continuous_const)), integral_finset_sum _ fun d _ => averaged (cz.mul (continuous_const.mul (cD d b))), integral_mul_const, no_rim]
    have l : ∀ d, ∫ θ, conj (rim θ) * (conj (D (rim θ) d a) * g d b) ∂around = 0 := fun d => by
      simp only [← mul_assoc]
      rw [integral_mul_const, (no_coefficient (hD _ _) (z0 _ _)).2, zero_mul]
    have r : ∀ d, ∫ θ, conj (rim θ) * (g a d * D (rim θ) d b) ∂around = g a d * deriv (fun z => D z d b) 0 := fun d => by
      simp only [mul_left_comm (conj _)]
      rw [integral_const_mul, coefficient (hD _ _)]
    simp only [l, r]
    simp [Matrix.mul_apply, head]

omit [DecidableEq ι] in
/-- A matrix of this form has averages. -/
theorem averaged_entry {m : ℝ → Matrix ι ι ℂ} {D : ℂ → Matrix ι ι ℂ} {g g' : Matrix ι ι ℂ} (h : ∀ θ, m θ = (D (rim θ))ᴴ * g + g' + g * D (rim θ)) (hD : ∀ a b, Good fun z => D z a b) (a b : ι) : Continuous fun θ => m θ a b := by
  have cD : ∀ a b, Continuous fun θ => D (rim θ) a b := fun a b => (hD a b).continuous
  have cc : ∀ a b, Continuous fun θ => conj (D (rim θ) a b) := fun a b => Complex.continuous_conj.comp (cD a b)
  have e : (fun θ => m θ a b) = fun θ => ∑ d, conj (D (rim θ) d a) * g d b + g' a b + ∑ d, g a d * D (rim θ) d b := by
    funext θ
    rw [h]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [e]
  exact ((continuous_finset_sum _ fun d _ => (cc d a).mul continuous_const).add continuous_const).add (continuous_finset_sum _ fun d _ => continuous_const.mul (cD d b))

/-- The derivatives of a splitting at an event with the distance `ρ`: `N` is the time derivative of the metric on the axis, `gτ` and `gρ` are the derivatives of `g`, and `Yτ`, `Yρ`, `Yz` are those of the analytic factor. -/
structure Moves (ρ : ℝ) (N : ℝ → Matrix ι ι ℂ) (g gτ gρ : Matrix ι ι ℂ) (Y X Yτ Yρ Yz : ℂ → Matrix ι ι ℂ) : Prop where
  time : ∀ θ, N θ = (Yτ (rim θ))ᴴ * g * Y (rim θ) + (Y (rim θ))ᴴ * gτ * Y (rim θ) + (Y (rim θ))ᴴ * g * Yτ (rim θ)
  space : ∀ θ, (Real.cos θ : ℂ) • N θ = (Yρ (rim θ))ᴴ * g * Y (rim θ) + (Y (rim θ))ᴴ * gρ * Y (rim θ) + (Y (rim θ))ᴴ * g * Yρ (rim θ)
  angle : ∀ θ, (-(ρ * Real.sin θ) : ℂ) • N θ = ((Complex.I * rim θ) • Yz (rim θ))ᴴ * g * Y (rim θ) + (Y (rim θ))ᴴ * g * ((Complex.I * rim θ) • Yz (rim θ))
  back : ∀ a b, Good fun z => X z a b
  goodτ : ∀ a b, Good fun z => Yτ z a b
  goodρ : ∀ a b, Good fun z => Yρ z a b
  goodz : ∀ a b, Good fun z => Yz z a b
  start : X 0 = 1
  zeroτ : Yτ 0 = 0
  zeroρ : Yρ 0 = 0
  inverse : ∀ θ, Y (rim θ) * X (rim θ) = 1

/-- The product with the inverse has the same first coefficient, if the factor is zero in the middle. -/
theorem head_mul {F X : ℂ → Matrix ι ι ℂ} (hF : ∀ a b, Good fun z => F z a b) (hX : ∀ a b, Good fun z => X z a b) (F0 : F 0 = 0) (X0 : X 0 = 1) : head (fun z => F z * X z) = head F := by
  have mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have dF : ∀ a b, DifferentiableAt ℂ (fun z => F z a b) 0 := fun a b => (hF a b).differentiableAt Metric.isOpen_ball mem
  have dX : ∀ a b, DifferentiableAt ℂ (fun z => X z a b) 0 := fun a b => (hX a b).differentiableAt Metric.isOpen_ball mem
  ext a b
  have : HasDerivAt (fun z => (F z * X z) a b) (∑ d, (deriv (fun z => F z a d) 0 * X 0 d b + F 0 a d * deriv (fun z => X z d b) 0)) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun d _ => (dF a d).hasDerivAt.mul (dX d b).hasDerivAt
  rw [head, this.deriv, F0, X0]
  simp [Matrix.one_apply, head]

omit [DecidableEq ι] in
theorem good_mul {F X : ℂ → Matrix ι ι ℂ} (hF : ∀ a b, Good fun z => F z a b) (hX : ∀ a b, Good fun z => X z a b) (a b : ι) : Good fun z => (F z * X z) a b := by
  simp only [Matrix.mul_apply]
  exact Good.sum fun d _ => (hF a d).mul (hX d b)

/-- Two factors that cancel. -/
theorem pull {A B Y X g : Matrix ι ι ℂ} (i : Y * X = 1) : Xᴴ * (Aᴴ * g * Y + Yᴴ * B * Y + Yᴴ * g * A) * X = (A * X)ᴴ * g + B + g * (A * X) := by
  have i' : Xᴴ * Yᴴ = 1 := by rw [← Matrix.conjTranspose_mul, i, Matrix.conjTranspose_one]
  rw [Matrix.conjTranspose_mul]
  calc _ = Xᴴ * Aᴴ * g * (Y * X) + Xᴴ * Yᴴ * B * (Y * X) + Xᴴ * Yᴴ * g * (A * X) := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = _ := by rw [i, i']; simp only [Matrix.mul_one, Matrix.one_mul]

section moves
variable {ρ : ℝ} {N : ℝ → Matrix ι ι ℂ} {g gτ gρ : Matrix ι ι ℂ} {Y X Yτ Yρ Yz : ℂ → Matrix ι ι ℂ} (h : Moves ρ N g gτ gρ Y X Yτ Yρ Yz)
include h

/-- The time derivative, seen from the analytic factor. -/
noncomputable def seen (N : ℝ → Matrix ι ι ℂ) (X : ℂ → Matrix ι ι ℂ) (θ : ℝ) : Matrix ι ι ℂ := (X (rim θ))ᴴ * N θ * X (rim θ)

omit h [DecidableEq ι] in
theorem seen_smul (k : ℂ) (θ : ℝ) : k • seen N X θ = (X (rim θ))ᴴ * (k • N θ) * X (rim θ) := by
  rw [seen, Matrix.mul_smul, Matrix.smul_mul]

theorem seen_time (θ : ℝ) : seen N X θ = ((fun z => Yτ z * X z) (rim θ))ᴴ * g + gτ + g * (fun z => Yτ z * X z) (rim θ) := by
  rw [seen, h.time]
  exact pull (h.inverse θ)

theorem seen_space (θ : ℝ) : (Real.cos θ : ℂ) • seen N X θ = ((fun z => Yρ z * X z) (rim θ))ᴴ * g + gρ + g * (fun z => Yρ z * X z) (rim θ) := by
  rw [seen_smul, h.space]
  exact pull (h.inverse θ)

theorem seen_angle (θ : ℝ) : (-(ρ * Real.sin θ) : ℂ) • seen N X θ = ((fun z => (Complex.I * z) • Yz z * X z) (rim θ))ᴴ * g + 0 + g * (fun z => (Complex.I * z) • Yz z * X z) (rim θ) := by
  rw [seen_smul, h.angle]
  have := pull (A := (Complex.I * rim θ) • Yz (rim θ)) (B := 0) (g := g) (h.inverse θ)
  rwa [Matrix.mul_zero, Matrix.zero_mul, add_zero] at this

theorem turning_good (a b : ι) : Good fun z => ((Complex.I * z) • Yz z) a b :=
  ((Good.const Complex.I).mul (differentiable_id.diffContOnCl : Good fun z => z)).mul (h.goodz a b)

theorem turning_head : head (fun z => (Complex.I * z) • Yz z * X z) = Complex.I • Yz 0 := by
  rw [head_mul (F := fun z => (Complex.I * z) • Yz z) (turning_good h) h.back (by simp) h.start]
  ext a b
  have mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have d := (((hasDerivAt_id (0 : ℂ)).const_mul Complex.I).mul ((h.goodz a b).differentiableAt Metric.isOpen_ball mem).hasDerivAt).deriv
  simp only [id, mul_one, mul_zero, zero_mul, add_zero] at d
  exact d

theorem means_time : mean (seen N X) = gτ ∧ mean (fun θ => conj (rim θ) • seen N X θ) = g * head Yτ := by
  have := averages (m := seen N X) (D := fun z => Yτ z * X z) (g := g) (g' := gτ) (seen_time h) (good_mul h.goodτ h.back) (by simp [h.zeroτ])
  rwa [head_mul h.goodτ h.back h.zeroτ h.start] at this

theorem means_space : mean (fun θ => (Real.cos θ : ℂ) • seen N X θ) = gρ ∧ mean (fun θ => conj (rim θ) • (Real.cos θ : ℂ) • seen N X θ) = g * head Yρ := by
  have := averages (m := fun θ => (Real.cos θ : ℂ) • seen N X θ) (D := fun z => Yρ z * X z) (g := g) (g' := gρ) (seen_space h) (good_mul h.goodρ h.back) (by simp [h.zeroρ])
  rwa [head_mul h.goodρ h.back h.zeroρ h.start] at this

theorem means_angle : mean (fun θ => (-(ρ * Real.sin θ) : ℂ) • seen N X θ) = 0 ∧ mean (fun θ => conj (rim θ) • (-(ρ * Real.sin θ) : ℂ) • seen N X θ) = g * (Complex.I • Yz 0) := by
  have := averages (m := fun θ => (-(ρ * Real.sin θ) : ℂ) • seen N X θ) (D := fun z => (Complex.I * z) • Yz z * X z) (g := g) (g' := 0) (seen_angle h) (good_mul (turning_good h) h.back) (by simp)
  rwa [turning_head h] at this

theorem seen_continuous (a b : ι) : Continuous fun θ => seen N X θ a b :=
  averaged_entry (m := seen N X) (D := fun z => Yτ z * X z) (g := g) (g' := gτ) (seen_time h) (good_mul h.goodτ h.back) a b

/-- **The first coefficient of the analytic factor is a potential for the metric**: its time derivative. -/
theorem potential_time (ρ0 : ρ ≠ 0) : g * head Yτ = gρ := by
  have ρ0' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ρ0
  have c := seen_continuous h
  have cs : Continuous fun θ : ℝ => ((Real.sin θ : ℝ) : ℂ) := Complex.continuous_ofReal.comp Real.continuous_sin
  have cc : Continuous fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ) := Complex.continuous_ofReal.comp Real.continuous_cos
  rw [← (means_time h).2, ← (means_space h).1]
  ext a b
  have a3 : ∫ θ, -(ρ * Real.sin θ : ℂ) * seen N X θ a b ∂around = 0 := congrFun (congrFun (means_angle h).1 a) b
  have q : ∀ θ, conj (rim θ) * seen N X θ a b = (Real.cos θ : ℂ) * seen N X θ a b + Complex.I / ρ * (-(ρ * Real.sin θ : ℂ) * seen N X θ a b) := fun θ => by
    have p' : conj (rim θ) = Real.cos θ - Real.sin θ * Complex.I := by rw [rim_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [p']
    field_simp
    ring
  show ∫ θ, conj (rim θ) * seen N X θ a b ∂around = ∫ θ, (Real.cos θ : ℂ) * seen N X θ a b ∂around
  simp only [q]
  rw [integral_add (averaged (cc.mul (c a b))) (averaged (continuous_const.mul ((continuous_const.mul cs).neg.mul (c a b)))), integral_const_mul, a3, mul_zero, add_zero]

/-- The derivative of the potential in the direction outwards. -/
theorem potential_space (ρ0 : ρ ≠ 0) : (ρ : ℂ) • (g * head Yρ) + g * Yz 0 = (ρ : ℂ) • gτ := by
  have ρ0' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ρ0
  have c := seen_continuous h
  have cs : Continuous fun θ : ℝ => ((Real.sin θ : ℝ) : ℂ) := Complex.continuous_ofReal.comp Real.continuous_sin
  have cc : Continuous fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ) := Complex.continuous_ofReal.comp Real.continuous_cos
  have cz : Continuous fun θ => conj (rim θ) := Complex.continuous_conj.comp rim_continuous
  rw [← (means_space h).2, ← (means_time h).1]
  ext a b
  have b3 : ∫ θ, conj (rim θ) * (-(ρ * Real.sin θ : ℂ) * seen N X θ a b) ∂around = (g * (Complex.I • Yz 0)) a b := congrFun (congrFun (means_angle h).2 a) b
  have q : ∀ θ, seen N X θ a b = conj (rim θ) * ((Real.cos θ : ℂ) * seen N X θ a b) + -(Complex.I / ρ) * (conj (rim θ) * (-(ρ * Real.sin θ : ℂ) * seen N X θ a b)) := fun θ => by
    have r := rim_conj θ
    have p : rim θ = Real.cos θ + Real.sin θ * Complex.I := by rw [rim_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have r' : (Real.cos θ + Real.sin θ * Complex.I) * conj (rim θ) = 1 := by rw [← p]; exact r
    field_simp
    linear_combination -(seen N X θ a b) * r'
  have whole : ∫ θ, seen N X θ a b ∂around = ∫ θ, conj (rim θ) * ((Real.cos θ : ℂ) * seen N X θ a b) ∂around + -(Complex.I / ρ) * (g * (Complex.I • Yz 0)) a b := by
    rw [← b3, ← integral_const_mul, ← integral_add (averaged (cz.mul (cc.mul (c a b)))) (averaged (continuous_const.mul (cz.mul ((continuous_const.mul cs).neg.mul (c a b)))))]
    exact integral_congr_ae (Eventually.of_forall q)
  show (ρ : ℂ) * (∫ θ, conj (rim θ) * ((Real.cos θ : ℂ) * seen N X θ a b) ∂around) + (g * Yz 0) a b = (ρ : ℂ) * ∫ θ, seen N X θ a b ∂around
  rw [whole, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  field_simp
  linear_combination (g * Yz 0) a b * Complex.I_sq
end moves

#print axioms coefficient
#print axioms no_coefficient
#print axioms no_rim
#print axioms three
#print axioms averages
#print axioms averaged_entry
#print axioms head_mul
#print axioms good_mul
#print axioms pull
#print axioms seen_smul
#print axioms seen_time
#print axioms seen_space
#print axioms seen_angle
#print axioms turning_good
#print axioms turning_head
#print axioms means_time
#print axioms means_space
#print axioms means_angle
#print axioms seen_continuous
#print axioms potential_time
#print axioms potential_space
end Obeys
