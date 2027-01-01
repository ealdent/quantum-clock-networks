import SplitMomentCellMass

/-! # Lifting estimates on words to absolute coefficient estimates on blocks -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick SplitADM Cost
open Wave.Cube (Frequency side)
open Grid (gram)
open Cloud (S t Word)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

attribute [local irreducible] kinetic potential

variable {ι A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

private theorem block_compare (F : Family ι A) (G : Family ι B)
    (L : A →ₗ[ℂ] ℂ) (R : B →ₗ[ℂ] ℂ)
    {P : Block ι} {p : List ι → Prop} (hp : P.On p) (w : List ι → ℝ) (D : ℝ)
    (h : ∀ l, p l → ‖L (F.W l) - R (G.W l)‖ ≤ D * w l) :
    ‖L (P.wick F) - R (P.wick G)‖ ≤ D * weighted P w := by
  simp only [Block.wick,map_sum,map_smul,smul_eq_mul,←Finset.sum_sub_distrib,
    ←mul_sub,weighted,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  by_cases he : P.c i = 0
  · simp [he]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm D]
  exact mul_le_mul_of_nonneg_left (h _ (hp i hi he)) (abs_nonneg _)

/-- The same coefficients are used on each side of the comparison. -/
theorem pair_compare (F : Family ι A) (G : Family ι B)
    (L : A →ₗ[ℂ] ℂ) (R : B →ₗ[ℂ] ℂ)
    {P Q : Block ι} {p q : List ι → Prop} (hp : P.On p) (hq : Q.On q)
    (a b : List ι → ℝ) (D : ℝ)
    (h : ∀ l m, p l → q m →
      ‖L (F.W l * F.W m) - R (G.W l * G.W m)‖ ≤ D * a l * b m) :
    ‖L (P.wick F * Q.wick F) - R (P.wick G * Q.wick G)‖ ≤ D * weighted P a * weighted Q b := by
  refine block_compare F G (L.comp (LinearMap.mulLeft ℂ (P.wick F)))
    (R.comp (LinearMap.mulLeft ℂ (P.wick G))) hq b _ ?_
  intro m hm
  rw [mul_right_comm D]
  refine block_compare F G (L.comp (LinearMap.mulRight ℂ (F.W m)))
    (R.comp (LinearMap.mulRight ℂ (G.W m))) hp a _ ?_
  intro l hl
  rw [mul_right_comm D]
  exact h l m hl hm

theorem pair_bound (F : Family ι A) (L : A →ₗ[ℂ] ℂ)
    {P Q : Block ι} {p q : List ι → Prop} (hp : P.On p) (hq : Q.On q)
    (a b : List ι → ℝ) (D : ℝ)
    (h : ∀ l m, p l → q m → ‖L (F.W l * F.W m)‖ ≤ D * a l * b m) :
    ‖L (P.wick F * Q.wick F)‖ ≤ D * weighted P a * weighted Q b := by
  simpa only [LinearMap.zero_apply,sub_zero] using
    pair_compare F F L 0 hp hq a b D (fun l m hl hm => by
      rw [LinearMap.zero_apply,sub_zero]; exact h l m hl hm)

theorem four_bound (F : Family ι A) (L : A →ₗ[ℂ] ℂ)
    {P Q R T : Block ι} {p q r s : List ι → Prop}
    (hp : P.On p) (hq : Q.On q) (hr : R.On r) (hs : T.On s)
    (a b c d : List ι → ℝ) (D : ℝ)
    (h : ∀ l m u v, p l → q m → r u → s v →
      ‖L (F.W l * F.W m * F.W u * F.W v)‖ ≤ D * a l * b m * c u * d v) :
    ‖L (P.wick F * Q.wick F * R.wick F * T.wick F)‖ ≤
      D * weighted P a * weighted Q b * weighted R c * weighted T d := by
  rw [mul_assoc (P.wick F * Q.wick F)]
  refine pair_bound F (L.comp (LinearMap.mulLeft ℂ (P.wick F * Q.wick F))) hr hs c d _ ?_
  intro u v hu hv
  rw [show D * weighted P a * weighted Q b * c u * d v =
    D * c u * d v * weighted P a * weighted Q b by ring]
  refine pair_bound F (L.comp (LinearMap.mulRight ℂ (F.W u * F.W v))) hp hq a b _ ?_
  intro l m hl hm
  change ‖L ((F.W l * F.W m) * (F.W u * F.W v))‖ ≤ _
  rw [←mul_assoc]
  exact (h l m u v hl hm hu hv).trans_eq (by ring)

#print axioms pair_compare
#print axioms pair_bound
#print axioms four_bound
end ADM.Split.Moment
