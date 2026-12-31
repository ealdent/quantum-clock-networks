import ModularTime.AreaInverse
import ModularTime.AreaRisk

/-! From a finite observed score distribution to squared error.
All meter biases are allowed to point in the same direction. -/
noncomputable section
namespace ModularTime.Gowdy.Design
open Real Finset Pair

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

theorem offset (w a f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, |g i-f i| ≤ a i) :
    |(∑ i, w i*g i) - ∑ i, w i*f i| ≤ ∑ i, w i*a i := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (hb i) (hw i)

theorem risk_transfer {x C S δ D μ F : ℝ}
    (P Z : Ω → ℝ) (est : ℝ → ℝ) (hp : ∀ i, 0 ≤ P i) (h1 : ∑ i, P i = 1)
    (hD : 0 ≤ D) (hS : 0 < S)
    (hsep : δ*S = 1+D) (hb : |μ-F| ≤ D)
    (hest : ∀ y, S * |est y - x| ≤ C * |y-F|)
    (hsecond : ∑ i, P i*(Z i-μ)^2 ≤ 3) :
    (∑ i, P i*(est (Z i)-x)^2) ≤ 3*C^2*δ^2 := by
  have hbound (i : Ω) : S^2*(est (Z i)-x)^2 ≤ C^2*((1+D)*((Z i-μ)^2+D)) := by
    have ha := pow_le_pow_left₀ (mul_nonneg hS.le (abs_nonneg _)) (hest (Z i)) 2
    rw [mul_pow,sq_abs,mul_pow,sq_abs] at ha
    have ht : |Z i-F| ≤ |Z i-μ|+D :=
      (abs_sub_le _ μ _).trans (add_le_add_left hb _)
    have hu := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hu
    refine ha.trans (mul_le_mul_of_nonneg_left (hu.trans ?_) (sq_nonneg _))
    have he : (1+D)*((Z i-μ)^2+D) = (|Z i-μ|+D)^2+D*(|Z i-μ|-1)^2 := by
      conv_lhs => rw [← sq_abs (Z i-μ)]
      ring
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg hD (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hS)
  calc
    _ ≤ ∑ i, P i * (C^2 * ((1+D)*((Z i-μ)^2+D))) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hbound i) (hp i)
    _ = C^2 * ((1+D)*((∑ i, P i*(Z i-μ)^2) + D)) := by
      have hw : (∑ i, P i*D) = D := by rw [← sum_mul,h1,one_mul]
      conv_rhs => rhs; rhs; rhs; rw [← hw]
      rw [← sum_add_distrib,mul_sum,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ C^2*(3*(1+D)^2) := mul_le_mul_of_nonneg_left
      (by nlinarith only [hD,sq_nonneg D,hsecond,mul_le_mul_of_nonneg_left hsecond hD]) (sq_nonneg _)
    _ = _ := by rw [← hsep]; ring

/-- At design value one the clipped inverse attains the prescribed risk
uniformly over targets and finite output laws satisfying the moment certificate. -/
theorem decision {h w a : ι → ℝ} {δ L : ℝ}
    (hL : 0 ≤ L) (hh : ∀ i, h i ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hδ : 0 < δ)
    (hsep : δ * strength h w = 1 + ∑ i, w i*a i) :
    ∃ est : ℝ → ℝ, ∀ x ∈ Set.Icc (0:ℝ) L, ∀ (g : ι → ℝ) (P Z : Ω → ℝ),
      (∀ i, 0 ≤ P i) → (∑ i, P i = 1) → (∀ i, |g i-meter (h i) x| ≤ a i) →
      (∑ i, P i*(Z i-∑ j, w j*g j)^2 ≤ 3) →
      (∑ i, P i*(est (Z i)-x)^2) ≤ 3*(64 * (freq 1 L)^4)^2*δ^2 := by
  obtain ⟨est,hest⟩ := decode hL hh hw
  refine ⟨est,fun x hx g P Z hp h1 hb hsecond => ?_⟩
  have hD := sum_nonneg (s:=univ) (fun i _ => mul_nonneg (hw i) (ha i))
  have hS : 0 < strength h w := pos_of_mul_pos_right (hsep.symm ▸
    (show 0 < 1 + ∑ i, w i*a i by linarith)) hδ.le
  exact risk_transfer P Z est hp h1 hD hS hsep
    (offset w a _ g hw hb) (fun y => (hest y).2 x hx) hsecond

end ModularTime.Gowdy.Design
