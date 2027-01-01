import ModularTime.AreaEarlyWidth

/-! Two kinds of adaptation penalty. The premises on squared error
are enough by conditioning on the common component of the two laws. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real
set_option maxHeartbeats 1350000

theorem common_component {a b m x y r : ℝ} (hm : 0 ≤ m)
    (h : (a-b)^2 ≤ 2*(x+y)) (hx : m*x ≤ r) (hy : m*y ≤ r) :
    m*(a-b)^2 ≤ 4*r := by
  linarith only [mul_le_mul_of_nonneg_left h hm,hx,hy]

theorem low_penalty {a b ε v z x y r : ℝ} (he : 0 ≤ ε) (hu : ε ≤ 1) (hv : 0 < v)
    (hz : 1 ≤ z) (hy : 0 ≤ y)
    (h : (a-b)^2 ≤ 2*(x+y)) (h₁ : v*(ε/v)*x ≤ r) (h₂ : z*y ≤ r) :
    ε*(a-b)^2 ≤ 4*r := by
  rw [mul_div_cancel₀ _ hv.ne'] at h₁
  exact common_component he h h₁ ((mul_le_mul_of_nonneg_right (hu.trans hz) hy).trans h₂)

def corruption (ε a b n p : ℝ) := ε*a/(n*p*b)

theorem high_feasible {ε a b n p : ℝ} (he : 0 < ε) (hu : ε ≤ 1) (ha : 0 < a)
    (hb : a ≤ b) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    0 < corruption ε a b n p ∧ corruption ε a b n p ≤ 1 ∧
    corruption ε a b n p * (n*p*(b/a)) = ε := by
  have h₀ := ha.trans_le hb
  have h₁ := one_pos.trans_le hn
  have h₂ := one_pos.trans_le hp
  unfold corruption
  refine ⟨by positivity,?_,by field_simp⟩
  rw [div_le_one (by positivity)]
  exact (mul_le_of_le_one_left ha.le hu).trans
    (hb.trans (le_mul_of_one_le_left h₀.le (one_le_mul_of_one_le_of_one_le hn hp)))

theorem high_penalty {ε a b n p x y r : ℝ} (he : 0 < ε) (hu : ε ≤ 1)
    (ha : 0 < a) (hb : 2*a ≤ b) (hn : 0 < n) (hp : 0 < p)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (a-b)^2 ≤ 2*(x+y))
    (h₁ : n/a^2*corruption ε a b n p*x ≤ r) (h₂ : n/b^2*y ≤ r) :
    ε*min n (b/(p*a)) ≤ 16*r := by
  have h₀ : 0 < b := by linarith only [ha,hb]
  let m := ε*min n (b/(p*a))/b^2
  have hm : 0 ≤ m := by unfold m;positivity
  have hi : m ≤ n/a^2*corruption ε a b n p := by
    unfold m corruption
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) he.le)
      (sq_nonneg b)).trans
    exact le_of_eq (by field_simp)
  have hj : m ≤ n/b^2 :=
    div_le_div_of_nonneg_right ((mul_le_of_le_one_left
      (le_min hn.le (by positivity : 0 ≤ b/(p*a))) hu).trans (min_le_left _ _)) (sq_nonneg b)
  have hk := common_component hm h
    ((mul_le_mul_of_nonneg_right hi hx).trans h₁) ((mul_le_mul_of_nonneg_right hj hy).trans h₂)
  have hs : b^2 ≤ 4*(a-b)^2 := by
    linarith only [pow_le_pow_left₀ h₀.le (show b ≤ 2*(b-a) by linarith only [hb]) 2]
  have heq : m*b^2 = ε*min n (b/(p*a)) := div_mul_cancel₀ _ (by positivity)
  linarith only [hk,mul_le_mul_of_nonneg_left hs hm,heq]

end ModularTime.Gowdy.Early
