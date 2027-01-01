import ClockFlow.SpectralCut

/-! The complete deficit for arbitrary endpoint effects, including
singular and noncommuting ones. Work with x = (I+(κ²-1)P A)v on the
ground space. This avoids any use of inverse endpoint probabilities. -/
noncomputable section
namespace ClockFlow.Distance
open Finset Module
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype J] {t : ℝ}

def detector (B : End ℝ E) := ∀ y, inner ℝ y (B y) = ‖B y‖^2

theorem detector.split {B : End ℝ E} (h : detector B) (y : E) :
    ‖y‖^2 = ‖B y‖^2 + ‖y-B y‖^2 := by rw [norm_sub_sq_real,h y]; ring

theorem detector.bound {B : End ℝ E} (h : detector B) (y : E) : ‖B y‖^2 ≤ ‖y‖^2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (h.split y).symm

namespace Spectrum
variable (S : Spectrum J E t) (m : ℕ) (B : End ℝ E) (v a : E)

def input := v + (wave m t ^ 2 - 1) • S.P a
def filtered := S.input m v a - wave m t • act S.T m a
def error := S.filtered m v a - B (S.input m v a)
def deficit := inner ℝ (S.input m v a) (v-S.P a) - ‖B (S.input m v a)‖^2
def spread (j : J) := (1-wave m (S.x j)^2) * ‖wave m t • S.Q j a‖^2

theorem spread_nonneg (j : J) : 0 ≤ S.spread m a j :=
  mul_nonneg (slack (S.band j) m) (sq_nonneg _)

theorem ground_filtered (h : S.P v = v) : S.P (S.filtered m v a) = v-S.P a := by
  rw [filtered,input,map_sub,map_add,map_smul,map_smul,S.proj,h,S.ground_act]
  module

theorem excited_filtered (h : S.P v = v) (j : J) :
    S.Q j (S.filtered m v a) = -wave m (S.x j) • (wave m t • S.Q j a) := by
  have q : S.Q j v = 0 := by rw [← h,S.away]
  rw [filtered,input,map_sub,map_add,map_smul,map_smul,S.away,q,S.excited_act]
  module

theorem work (h : S.P v = v) (p : inner ℝ v a = ‖a‖^2) :
    inner ℝ (S.input m v a) (v-S.P a) = ‖v-S.P a‖^2 + ∑ j, ‖wave m t • S.Q j a‖^2 := by
  simp only [input,inner_add_left,inner_sub_right,real_inner_smul_left,norm_sub_sq_real,
    real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← mul_sum]
  rw [real_inner_comm v (S.P a),S.project h,p,S.parseval a]
  ring

theorem decomposition (h : S.P v = v) (p : inner ℝ v a = ‖a‖^2) :
    inner ℝ (S.input m v a) (v-S.P a) = ‖S.filtered m v a‖^2 + ∑ j, S.spread m a j := by
  rw [S.work _ _ _ h p,S.parseval (S.filtered m v a),S.ground_filtered _ _ _ h,add_assoc,
    ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [S.excited_filtered _ _ _ h,spread]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,neg_sq]
  ring

theorem exact_price (h : S.P v = v) (p : inner ℝ v a = ‖a‖^2) (r : detector B)
    (far : ∀ k ≤ m, B ((S.T^k) a) = 0) :
    S.deficit m B v a = ‖S.error m B v a‖^2 + ∑ j, S.spread m a j := by
  have e : B (S.filtered m v a) = B (S.input m v a) := by
    rw [filtered,map_sub,map_smul,vanish_act S.T B a m far,smul_zero,sub_zero]
  rw [deficit,S.decomposition _ _ _ h p,r.split (S.filtered m v a),e,error]
  ring

theorem operator_bound (h : S.P v = v) (p : inner ℝ v a = ‖a‖^2) (r : detector B)
    (far : ∀ k ≤ m, B ((S.T^k) a) = 0) :
    ‖B (S.input m v a)‖^2 ≤ inner ℝ (S.input m v a) (v-S.P a) := by
  apply sub_nonneg.mp
  change 0 ≤ S.deficit m B v a
  rw [S.exact_price _ _ _ _ h p r far]
  exact add_nonneg (sq_nonneg _) (sum_nonneg fun j _ => S.spread_nonneg m a j)

end Spectrum
end ClockFlow.Distance
