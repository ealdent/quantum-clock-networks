import ClockFlow.CutError

/-! A separate probability estimate at each cut, using only one
endpoint deficit. U can be any detector separating the two balls. -/
noncomputable section
namespace ClockFlow.Distance.Spectrum
open Finset Module
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype J] {t : ℝ} {k l m : ℕ}
    (S : Spectrum J E t) (B : End ℝ E) (v a : E)

theorem tight_error (h : S.P v = v) (p : inner ℝ v a = ‖a‖^2) (r : detector B)
    (far : ∀ n ≤ m, B ((S.T^n) a) = 0) (e : k+l = m) :
    ‖S.mismatch B v a k l m‖^2 ≤ S.deficit m B v a +
      (wave l t ^ 2 - 1) * ‖S.P (S.error m B v a)‖^2 := by
  have q : ∑ j, ‖S.Q j (S.mismatch B v a k l m)‖^2 ≤
      ∑ j, (S.spread m a j + ‖S.Q j (S.error m B v a)‖^2) := by
    apply sum_le_sum
    intro j _
    rw [S.miss_excited _ _ _ h]
    exact cut_point (S.band j) e _ _
  rw [sum_add_distrib] at q
  rw [S.parseval,S.miss_ground _ _ _ h,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,neg_sq,
    S.exact_price _ _ _ _ h p r far,S.parseval (S.error m B v a)]
  linarith

theorem cut_error (ht : 1 < t) (h : S.P v = v) (p : inner ℝ v a = ‖a‖^2)
    (r : detector B) (far : ∀ n ≤ m, B ((S.T^n) a) = 0) (e : k+l = m) :
    ‖S.mismatch B v a k l m‖^2 ≤ wave l t ^ 2 * S.deficit m B v a := by
  have q : ‖S.P (S.error m B v a)‖^2 ≤ S.deficit m B v a := by
    rw [S.exact_price _ _ _ _ h p r far]
    exact (S.contract _).trans (le_add_of_nonneg_right (sum_nonneg fun j _ =>
      S.spread_nonneg m a j))
  have d : 0 ≤ wave l t ^ 2 - 1 := by nlinarith [exterior_ge ht l]
  linarith [S.tight_error _ _ _ h p r far e,mul_le_mul_of_nonneg_left q d]

theorem cut_probability (ht : 1 < t) (h : S.P v = v) (p : inner ℝ v a = ‖a‖^2)
    (r : detector B) (far : ∀ n ≤ m, B ((S.T^n) a) = 0) (e : k+l = m)
    (U : End ℝ E) (u : detector U)
    (left : ∀ n ≤ k, U ((S.T^n) a) = (S.T^n) a)
    (right : ∀ n ≤ l, U ((S.T^n) (B (S.input m v a))) = 0) :
    ‖(wave k t * wave m t) • S.P a - S.P (U (S.aim v a k l m))‖^2 ≤
      wave l t ^ 2 * S.deficit m B v a := by
  have f : U (act S.T k a) = act S.T k a := by
    have w := vanish_act S.T (U-1) a k
      (fun i hi => by rw [LinearMap.sub_apply,End.one_apply,left i hi,sub_self])
    rwa [LinearMap.sub_apply,End.one_apply,sub_eq_zero] at w
  have g : S.P (U (S.mismatch B v a k l m)) =
      (wave k t * wave m t) • S.P a - S.P (U (S.aim v a k l m)) := by
    rw [mismatch,map_sub,map_add,map_smul,f,vanish_act _ _ _ _ right,add_zero,
      map_sub,map_smul,S.ground_act,smul_smul,mul_comm]
  rw [← g]
  exact (S.contract _).trans ((u.bound _).trans (S.cut_error _ _ _ ht h p r far e))

end ClockFlow.Distance.Spectrum
