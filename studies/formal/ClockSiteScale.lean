import Formal.ClockSiteEnvelope

/-!
Exact large-size cost of staying at two fixed sites in this family.
Even size-dependent choices of both axes only beat 2 by order 1/n.
At visibility one the optimal leading coefficient is one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

open Filter Topology

def optimum (b : ℝ) (n : ℕ) := sSup (Set.range fun v => predicted n v b)
def bracket (b u : ℝ) (n : ℕ) := (n:ℝ) * singletonRate n * (K n*leading b + u)

theorem bracket_limit (b u : ℝ) : Tendsto (bracket b u) atTop (𝓝 (2 * leading b)) := by
  let F (x : ℝ) := (1-x)*((1-2*x)*leading b+u*x)
  have k : ContinuousAt F 0 := by unfold F; fun_prop
  have v := (k.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat).div volume_limit
    (by norm_num : (1:ℝ)/2 ≠ 0)
  have p : F 0 / (1/2) = 2*leading b := by unfold F; ring
  rw [p] at v
  refine v.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have a : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have d := multiplicity_pos n
  simp only [Pi.div_apply,Function.comp_apply,F,bracket,singletonRate,volume,K]
  field_simp

variable {b : ℝ} (h : 0 ≤ b) (l : b ≤ 1)
include h l
theorem squeeze {n : ℕ} (p : 10 ≤ n) :
    bracket b (-(4*(b/(1+b)))) n ≤ n*(optimum b n-2) ∧
    n*(optimum b n-2) ≤ bracket b 6 n := by
  let V := Set.range fun v => predicted n v b
  have d := positive (by omega : 2 < n)
  have c : 2 + singletonRate n * (K n*leading b+6) ∈ upperBounds V := by
    rintro _ ⟨v,rfl⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (uniform p h l v) d.le)
  have y : predicted n (target b h) b ∈ V := ⟨_,rfl⟩
  have r : optimum b n ≤ 2+singletonRate n*(K n*leading b+6) := csSup_le ⟨_,y⟩ c
  have s : predicted n (target b h) b ≤ optimum b n := le_csSup ⟨_,c⟩ y
  rw [predicted,attained] at s
  unfold bracket
  rw [mul_assoc (n:ℝ),mul_assoc (n:ℝ) (singletonRate _),← sub_eq_add_neg]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _) <;> linarith

theorem best_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*(optimum b n-2)) atTop (𝓝 (2*leading b)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (bracket_limit b (-(4*(b/(1+b)))))
    (bracket_limit b 6) ?_ ?_
  · filter_upwards [eventually_ge_atTop 10] with n p using (squeeze h l p).1
  filter_upwards [eventually_ge_atTop 10] with n p using (squeeze h l p).2

theorem local_limit : Tendsto (optimum b) atTop (𝓝 2) := by
  have v := ((best_limit h l).mul tendsto_one_div_atTop_nhds_zero_nat).const_add 2
  rw [mul_zero,add_zero] at v
  refine v.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have k : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

omit h l in
theorem clear_limit : Tendsto (fun n : ℕ => (n:ℝ)*(optimum 1 n-2)) atTop (𝓝 1) := by
  have k := best_limit (b:=1) zero_le_one le_rfl
  norm_num [leading] at k
  exact k

end ClockNetwork.EdgeBell
