import ClockFlow.Rigidity

/-! Use unnormalized projections of the ground state onto the two
reading regions. No uniform profile or pre-existing chain is assumed. -/
noncomputable section
namespace ClockFlow.Distance
open Finset Real
variable {P G : Type*} [Fintype P] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {x : P → ℝ} {u v : P → G} {t a b q : ℝ} {m : ℕ}

def width (a : ℝ) := √(a*(1-a))
def odds (a b : ℝ) := (a*b)/(width a * width b)
def unit (a : ℝ) (u : P → G) := fun j => (width a)⁻¹ • u j

structure Regions (m : ℕ) (t a b : ℝ) (x : P → ℝ) (u v : P → G) : Prop where
  left : a ∈ Set.Ioo (0:ℝ) 1
  right : b ∈ Set.Ioo (0:ℝ) 1
  band : ∀ j, |x j| ≤ 1
  norms : (∑ j, ‖u j‖^2) = a*(1-a) ∧ (∑ j, ‖v j‖^2) = b*(1-b)
  separation : ∀ k : ℕ, k ≤ m → a*b*t^k + ∑ j, (x j)^k * overlap u v j = 0

theorem width_pos (h : a ∈ Set.Ioo (0:ℝ) 1) : 0 < width a :=
  sqrt_pos.mpr (mul_pos h.1 (sub_pos.mpr h.2))

theorem width_sq (h : a ∈ Set.Ioo (0:ℝ) 1) : width a ^ 2 = a*(1-a) :=
  sq_sqrt (mul_nonneg h.1.le (sub_nonneg.mpr h.2.le))

theorem unit_sum (h : a ∈ Set.Ioo (0:ℝ) 1) (e : (∑ j, ‖u j‖^2) = a*(1-a)) :
    ∑ j, ‖unit a u j‖^2 = 1 := by
  simp only [unit,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← mul_sum,e]
  rw [← width_sq h,← mul_pow,inv_mul_cancel₀ (width_pos h).ne',one_pow]

theorem Regions.normalized (e : Regions m t a b x u v) :
    Ends m t (odds a b) x (unit a u) (unit b v) := by
  refine ⟨e.band,unit_sum e.left e.norms.1,unit_sum e.right e.norms.2,?_⟩
  intro k hk
  have l (j : P) : x j ^ k * overlap (unit a u) (unit b v) j =
      (x j ^ k * overlap u v j)/(width a*width b) := by
    simp only [overlap,unit,real_inner_smul_left,real_inner_smul_right,div_eq_mul_inv,mul_inv]
    ring
  simp only [l,← sum_div,eq_neg_of_add_eq_zero_right (e.separation k hk),odds]
  ring

theorem odds_sq (p : a ∈ Set.Ioo (0:ℝ) 1) (r : b ∈ Set.Ioo (0:ℝ) 1) :
    odds a b ^ 2 * ((1-a)*(1-b)) = a*b := by
  rw [odds,div_pow,mul_pow,mul_pow,width_sq p,width_sq r]
  have a1 := p.1
  have b1 := r.1
  have a2 := sub_pos.mpr p.2
  have b2 := sub_pos.mpr r.2
  field_simp

theorem Regions.price (e : Regions m t a b x u v) (pt : 0 ≤ wave m t) :
    a*b*(wave m t)^2 ≤ (1-a)*(1-b) := by
  have w : 0 ≤ odds a b * wave m t := mul_nonneg (div_nonneg (mul_pos e.left.1 e.right.1).le
    (mul_pos (width_pos e.left) (width_pos e.right)).le) pt
  have q := pow_le_pow_left₀ w e.normalized.bound 2
  rw [mul_pow,one_pow] at q
  have n := mul_le_mul_of_nonneg_right q (mul_pos (sub_pos.mpr e.left.2)
    (sub_pos.mpr e.right.2)).le
  rw [← odds_sq e.left e.right]
  linarith

theorem Regions.tail (e : Regions m ((q+q⁻¹)/2) a b x u v) (h : 0 < q) :
    a*b ≤ 4*(q^m)^2*(1-a)*(1-b) := by
  have z : 0 < q^m := pow_pos h _
  have k := e.price (by rw [exterior h]; positivity)
  rw [exterior h] at k
  have d : 1 ≤ 4*(q^m)^2*((q^m+(q^m)⁻¹)/2)^2 := by
    field_simp
    nlinarith [sq_nonneg ((q^m)^2)]
  linarith [mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 4*(q^m)^2),
    mul_le_mul_of_nonneg_left d (mul_pos e.left.1 e.right.1).le]

end ClockFlow.Distance
