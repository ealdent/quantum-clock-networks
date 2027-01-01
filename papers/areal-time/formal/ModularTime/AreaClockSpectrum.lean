import ModularTime.AreaClockGap

/-! Identical eigenvalues can give very different point costs. For a
two-class partition the normalized Laplacian acts as 0 on constants,
as 1 on contrasts between classes and as n inside either class. -/
noncomputable section
namespace ModularTime.Gowdy.ClockGraph.Spectrum
open Real
set_option maxHeartbeats 1250000

variable {a b x y z u v n m ρ d E S : ℝ}

def kernel (n m ρ : ℝ) := 1 + (n/m-1)/(1+ρ) + (n-n/m)/(1+n*ρ)

theorem pointCS (ha : 0 < a) (hb : 0 < b) (x y z u v : ℝ) :
    (x+u*y+v*z)^2 ≤ (1+u^2/a+v^2/b)*(x^2+a*y^2+b*z^2) := by
  field_simp
  linarith only [mul_nonneg hb.le (sq_nonneg (a*y-u*x)),
    mul_nonneg ha.le (sq_nonneg (b*z-v*x)),sq_nonneg (a*v*y-b*u*z)]

theorem saturate (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    let d := 1+u^2/a+v^2/b
    let x := 1/d
    let y := u/a/d
    let z := v/b/d
    x+u*y+v*z = 1 ∧ x^2+a*y^2+b*z^2 = 1/d := by
  intro d x y z
  have h : 0 < d := by unfold d; positivity
  unfold x y z
  constructor
  · field_simp
    unfold d
    field_simp
  · field_simp
    unfold d
    field_simp

theorem eval (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : m ≤ n) (hr : 0 ≤ ρ)
    (x y z : ℝ) :
    (x+√(n/m-1)*y+√(n-n/m)*z)^2 ≤
      kernel n m ρ * (x^2+y^2+z^2+ρ*(y^2+n*z^2)) := by
  have hm' := one_pos.trans_le hm
  have hn' := one_pos.trans_le hn
  have he := pointCS (by positivity : 0 < 1+ρ) (by positivity : 0 < 1+n*ρ)
    x y z √(n/m-1) √(n-n/m)
  have h1 : 0 ≤ n/m-1 := sub_nonneg.mpr ((one_le_div hm').mpr hl)
  have h2 : 0 ≤ n-n/m := sub_nonneg.mpr (div_le_self hn'.le hm)
  rw [Real.sq_sqrt h1,Real.sq_sqrt h2,
    show x^2+(1+ρ)*y^2+(1+n*ρ)*z^2 = x^2+y^2+z^2+ρ*(y^2+n*z^2) by ring] at he
  exact he

theorem balanced (hn : 2 ≤ n) (hr : 0 < ρ) :
    1 ≤ kernel n (n/2) ρ ∧ kernel n (n/2) ρ ≤ 1+2/ρ := by
  have hp : 0 < n := by linarith
  rw [kernel,show n/(n/2) = 2 by field_simp]
  constructor
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by norm_num; positivity))
      (div_nonneg (by linarith) (by positivity))
  have h1 : (2-1:ℝ)/(1+ρ) ≤ 1/ρ := by
    rw [div_le_div_iff₀ (by positivity) hr]
    linarith
  have h2 : (n-2)/(1+n*ρ) ≤ 1/ρ := by
    rw [div_le_div_iff₀ (by positivity) hr]
    linarith
  rw [show (2:ℝ)/ρ = 1/ρ+1/ρ by ring]
  linarith only [h1,h2]

theorem isolated (hn : 0 < n) (hr : 0 ≤ ρ) :
    kernel n 1 ρ = (n+ρ)/(1+ρ) ∧
    1/kernel n 1 ρ = boundGap (1/n) ρ := by
  have h : kernel n 1 ρ = (n+ρ)/(1+ρ) := by
    rw [kernel,div_one,sub_self,zero_div,add_zero]
    field_simp
    ring
  rw [h,boundGap]
  exact ⟨rfl, by field_simp⟩

theorem rare_excursion (hn : 1 ≤ n) (hS : S ≤ E*n)
    (hd : d ≤ 4) (hd' : 0 ≤ d) :
    1/n*S ≤ E ∧ 1/n*(1-1/n)*d ≤ 4/n := by
  have hp := one_pos.trans_le hn
  constructor
  · rw [one_div,inv_mul_eq_div,div_le_iff₀ hp]
    exact hS
  have h1 : 1/n*(1-1/n) ≤ 1/n :=
    mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  exact ((mul_le_mul_of_nonneg_right h1 hd').trans (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ 1/n))).trans_eq (by ring)

end ModularTime.Gowdy.ClockGraph.Spectrum
