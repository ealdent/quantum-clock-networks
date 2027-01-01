import ModularTime.AreaSharpScore
import ModularTime.AreaShared

/-! Expected cost suffices even for a random assignment of many
harmonics to the same system. The RMS bound keeps the coefficient on
the leading occupation term. -/
noncomputable section
namespace ModularTime.Gowdy.Sharp
open Real Finset Design
set_option maxHeartbeats 1000000

variable {I : Type*} [Fintype I] {J V D L W E A B : ℝ}

theorem fixed {a e u : I → ℝ} {g K : ℝ}
    (he : ∀ i, 0 ≤ e i) (hu : ∀ i, 0 < u i) (hJ : 0 ≤ J)
    (hL : 0 ≤ L) (hk : K ≤ L*∑ i, u i*e i)
    (hv : ∑ i, a i^2 ≤ V) (hd : ∑ i, a i^2/u i ≤ D)
    (hg : |g| ≤ √(∑ i, a i^2) + (∑ i, a i*√(e i)) + (1+√3)*√(J*K)) :
    |g| ≤ √V + (√D+(1+√3)*√(J*L))*√(∑ i, u i*e i) := by
  have hf := weighted_Cauchy a (fun i => √(e i)) hu
  simp only [Real.sq_sqrt (he _)] at hf
  have hx := sum_nonneg (s:=univ) (fun i _ => mul_nonneg (hu i).le (he i))
  have hp := (sum_nonneg (s:=univ)
    (fun i _ => div_nonneg (sq_nonneg (a i)) (hu i).le)).trans hd
  have h1 := Real.le_sqrt_of_sq_le (hf.trans (mul_le_mul_of_nonneg_right hd hx))
  rw [Real.sqrt_mul hp] at h1
  have h2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk hJ)
  rw [← mul_assoc,Real.sqrt_mul (mul_nonneg hJ hL)] at h2
  linarith only [hg,Real.sqrt_le_sqrt hv,h1,mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ 1+√3)]

theorem average (p e g : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (he : ∀ i, 0 ≤ e i) (hc : ∑ i, p i*e i ≤ E) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hg : ∀ i, |g i| ≤ A+B*√(e i)) :
    ∑ i, p i*(g i)^2 ≤ (A+B*√E)^2 := by
  have hu := Meter.row_bound p (fun i => √(e i)) hp
  simp only [hs,one_mul,Real.sq_sqrt (he _)] at hu
  have hm := Real.le_sqrt_of_sq_le (hu.trans hc)
  have hE := (sum_nonneg (s:=univ) (fun i _ => mul_nonneg (hp i) (he i))).trans hc
  have ht (i : I) : p i*g i^2 ≤ p i*A^2+2*A*B*(p i*√(e i))+B^2*(p i*e i) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hg i) 2
    rw [sq_abs,add_sq,mul_pow,Real.sq_sqrt (he i)] at h
    linarith only [mul_le_mul_of_nonneg_left h (hp i)]
  apply le_trans (sum_le_sum (fun i _ => ht i))
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,hs,← mul_sum,← mul_sum,
    add_sq,mul_pow,Real.sq_sqrt hE]
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg B),
    mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*A*B)]

/-- A batch has M distinct copies for each frequency, possibly
reusing a copy for another frequency. u is the weight per address. -/
theorem batch {M : ℕ} (hm : 0 < (M:ℝ)) (w α : I → ℝ) (hw : ∀ i, 0 < w i) :
    let a := fun j : Fin M × I => |α j.2|/M
    let u := fun j : Fin M × I => w j.2/M
    (∑ j, (a j)^2) = (∑ i, α i ^2)/M ∧
    (∑ j, (a j)^2 / u j) = ∑ i, (α i)^2/w i := by
  intro a u
  constructor
  · rw [Fintype.sum_prod_type]
    simp only [a,div_pow,sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_div]
    field_simp
  · rw [Fintype.sum_prod_type]
    simp only [a,u,div_pow,sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have := hw i
    field_simp

end ModularTime.Gowdy.Sharp
