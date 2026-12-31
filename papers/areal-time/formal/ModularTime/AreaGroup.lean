import ModularTime.AreaRoot
import ModularTime.AreaLower
import ModularTime.GowBudget

/-! Comparing the design with one sign per disjoint pair to the design
with raw positions at arbitrarily selected individual frequencies. -/
noncomputable section
namespace ModularTime.Gowdy.Design
open Real Finset
set_option maxHeartbeats 1000000
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
variable {m T : ℝ} {n : ι → ℝ} {g : ι → κ}

def group (g : ι → κ) (n : ι → ℝ) (j : κ) :=
  (∑ i : ι with g i = j, n i)/5

def small (g : ι → κ) := ∀ j, #{i : ι | g i = j} ≤ 5

theorem group_caps (hg : small g) (hm : 0 ≤ m) (hT : 0 ≤ T)
    (hn : n ∈ feasible m (2*T)) :
    group g n ∈ feasible m T ∧ ∀ i, n i ≤ 5*group g n (g i) := by
  have hn0 (i : ι) : 0 ≤ n i := hn.1.1 i
  refine ⟨⟨⟨fun j => ?_,fun j => ?_⟩,?_⟩,fun i => ?_⟩
  · exact div_nonneg (sum_nonneg (fun i _ => hn0 i)) (by norm_num)
  · change group g n j ≤ m
    have he : (∑ i : ι with g i = j, n i) ≤ (5:ℝ)*m := by
      refine (sum_le_card_nsmul _ _ _ (fun i _ => hn.1.2 i)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg j) hm
    unfold group; linarith only [he]
  · change (∑ j, group g n j) ≤ T
    unfold group
    rw [← sum_div, sum_fiberwise]
    linarith only [hT,show (∑ i, n i) ≤ 2*T from hn.2]
  · have h := single_le_sum (f:=n) (fun i _ => hn0 i)
      (show i ∈ (univ.filter fun z : ι => g z = g i) by simp)
    unfold group;linarith only [h]

theorem local_comparison {d D u U a b H C : ℝ}
    (hd : 0 ≤ d) (hD : 0 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hH : 5 ≤ H) (hC : 0 ≤ C) (hC' : 5*H ≤ C^2)
    (hn : a ≤ 5*b) (hg : D ≤ H*d) (he : C*u ≤ U) :
    a*u^2/(1+d*a) ≤ b*U^2/(1+D*b)/5 := by
  have hh : 0 ≤ H := by linarith
  have h₁ : a*(1+D*b) ≤ H*b*(1+d*a) := by
    nlinarith only [hn,mul_le_mul_of_nonneg_right hH hb,mul_le_mul_of_nonneg_right hg
      (mul_nonneg ha hb)]
  have h₂ : 5*H*u^2 ≤ U^2 := by
    exact (mul_le_mul_of_nonneg_right hC' (sq_nonneg _)).trans
      (by rw [← mul_pow];exact pow_le_pow_left₀ (mul_nonneg hC hu) he 2)
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 5*u^2),
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ b*(1+d*a))]

theorem group_value {d u : ι → ℝ} {D U : κ → ℝ} {H C : ℝ}
    (hg : small g) (hm : 0 ≤ m) (hT : 0 ≤ T) (hn : n ∈ feasible m (2*T))
    (hd : ∀ i, 0 ≤ d i) (hD : ∀ j, 0 ≤ D j) (hu : ∀ i, 0 ≤ u i)
    (hH : 5 ≤ H) (hC : 0 ≤ C) (hC' : 5*H ≤ C^2)
    (hc : ∀ i, D (g i) ≤ H*d i) (he : ∀ i, C*u i ≤ U (g i)) :
    value d u n ≤ value D U (group g n) := by
  obtain ⟨hb,hb'⟩ := group_caps hg hm hT hn
  unfold value
  rw [← sum_fiberwise univ g]
  apply sum_le_sum
  intro j _
  let F := group g n j * U j ^ 2 / (1+D j*group g n j)
  have hj : 0 ≤ group g n j := hb.1.1 j
  have hv : 0 ≤ F := by have := hD j;unfold F;positivity
  have ht (i : ι) (hi : i ∈ (univ.filter fun a : ι => g a = j)) :
      n i*u i^2/(1+d i*n i) ≤ F/5 := by
    have eq := (mem_filter.mp hi).2
    subst j
    exact local_comparison (hd i) (hD _) (hn.1.1 i) hj (hu i) hH hC hC' (hb' i) (hc i) (he i)
  refine (sum_le_card_nsmul _ _ _ ht).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hg j :
    (#{i : ι | g i = j} : ℝ) ≤ 5) (by positivity : 0 ≤ F/5)).trans_eq (by unfold F;ring)

end ModularTime.Gowdy.Design
