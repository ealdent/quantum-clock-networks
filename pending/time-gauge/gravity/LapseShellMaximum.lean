import LapseShellCritical

/-! # A sharper one-dimensional flux estimate

The Young parameter is the common horizon, not the running frequency.
An ℓ¹ budget then bounds all powers by a linear function of the horizon. -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open Finset

theorem budget {x cost : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n)
    (hb : ∀ n, 0 ≤ cost n) (hs : Summable cost)
    (hd : ∀ (n : ℕ) (h : ℝ), (n:ℝ)+1 ≤ h → 4*h*(x (n+1)-x n) ≤
      4*h^2*cost n + (x (n+1)+x n)) (N : ℕ) :
    x N ≤ 2 * (x 0 + ∑' n, cost n) * ((N:ℝ)+1) := by
  let H := (N:ℝ)+1
  have hp : 0 < H := by unfold H; positivity
  obtain ⟨M,hM,hmax⟩ := exists_max_image (range (N+1)) x (nonempty_range_iff.mpr (by omega))
  have hm : M ≤ N := Nat.le_of_lt_succ (mem_range.mp hM)
  have hcap (n : ℕ) (hn : n < M) : 4*H*(x (n+1)-x n) ≤ 4*H^2*cost n + 2*x M := by
    have hl : (n : ℝ)+1 ≤ H := by unfold H; exact_mod_cast (show n+1 ≤ N+1 by omega)
    refine (hd n H hl).trans (add_le_add le_rfl ?_)
    rw [two_mul]
    exact add_le_add (hmax (n+1) (mem_range.mpr (by omega)))
      (hmax n (mem_range.mpr (by omega)))
  have he := sum_le_sum (s:=range M) (fun n hn => hcap n (mem_range.mp hn))
  rw [←mul_sum,sum_range_sub,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at he
  have h₁ := mul_le_mul_of_nonneg_left (hs.sum_le_tsum (range M) (fun n _ => hb n))
    (by positivity : 0 ≤ 4*H^2)
  have h₂ := mul_le_mul_of_nonneg_right
    (show (M:ℝ) ≤ H by unfold H; exact_mod_cast (show M ≤ N+1 by omega))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hx M))
  have h₃ : H * x 0 ≤ H^2 * x 0 :=
    mul_le_mul_of_nonneg_right (by
      have hge : 1 ≤ H := by unfold H; simp
      nlinarith) (hx 0)
  refine (hmax N (mem_range.mpr (by omega))).trans ?_
  change x M ≤ 2 * _ * H
  apply le_of_mul_le_mul_left _ hp
  linarith only [he,h₁,h₂,h₃]

def ray (n : ℕ) : Index 1 := fun _ => n

theorem ray_injective : Function.Injective ray := fun _ _ h => congrFun h 0

theorem ray_step (n : ℕ) : next (ray n) 0 = ray (n+1) := by
  funext i
  fin_cases i
  simp [next,ray]

theorem ray_height (n : ℕ) : height (ray n) = (n:ℝ)+1 := by simp [ray,height,rank]

theorem eq_ray (k : Index 1) : k = ray (k 0) := by funext i; fin_cases i; rfl

namespace Array
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Array 1 E)

theorem line_budget (hb : Summable (fun n => s.defect (ray n) 0))
    (hs : Summable (fun n => |s.skew (ray n) 0| / ((n:ℝ)+1))) :
    ∃ A ≥ (0:ℝ), ∀ k, power (s.unit k) ≤ A * height k := by
  let c n := s.defect (ray n) 0 + |s.skew (ray n) 0| / ((n:ℝ)+1)
  have hn (n : ℕ) : 0 ≤ c n := add_nonneg
    (add_nonneg (power_nonneg _) (power_nonneg _)) (by positivity)
  have hsum : Summable c := hb.add hs
  have ha : 0 ≤ ∑' n, c n := tsum_nonneg hn
  refine ⟨2 * (power (s.unit (ray 0)) + ∑' n, c n),
    mul_nonneg (by norm_num) (add_nonneg (power_nonneg _) ha),fun k => ?_⟩
  rw [eq_ray k,ray_height]
  apply budget (x:=fun n => power (s.unit (ray n))) (fun n => power_nonneg _) hn hsum
  intro n h ht
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hn' : 0 < h := hp.trans_le ht
  have hh : s.skew (ray n) 0 ≤ h * (|s.skew (ray n) 0| / ((n:ℝ)+1)) :=
    (le_abs_self _).trans (by
      rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm]
      exact mul_le_mul_of_nonneg_right ht (abs_nonneg _))
  rw [←ray_step]
  have he : 4*h*(power (s.unit (next (ray n) 0))-power (s.unit (ray n))) ≤
        4*h*s.skew (ray n) 0 + (power (s.unit (next (ray n) 0))+power (s.unit (ray n))) +
        4*h^2*s.defect (ray n) 0 := flux_bound _ _ _ _ h
  unfold c
  have hu := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*h)
  linarith only [he,hu]

theorem line_failure {b R : ℝ} (hm : s.Mass 0) (hk : s.Contact b) (hp : 0 < b)
    (hv : ∀ k, power (s.back k) ≤ R)
    (hb : Summable (fun n => s.defect (ray n) 0)) :
    ¬ Summable (fun n => |s.skew (ray n) 0| / ((n:ℝ)+1)) := by
  intro hs
  obtain ⟨A,hA,ha⟩ := s.line_budget hb hs
  let C := A + |R| + 1
  have hc : 0 < C := by unfold C; positivity
  apply critical (d:=1) (by decide) (c:=b^2/(4*C)) (by positivity)
    (fun k => mul_nonneg (pow_nonneg (height_pos k).le 0) (power_nonneg (s.mark k))) _ hm
  intro k
  have ht := s.lower hk hp
    ((ha k).trans (mul_le_mul_of_nonneg_right
      (show A ≤ C by unfold C; linarith [abs_nonneg R]) (height_pos k).le))
    ((hv k).trans ((show R ≤ C by unfold C; linarith [le_abs_self R]).trans
      (le_mul_of_one_le_right hc.le (height_one k))))
  rw [div_le_iff₀ (by positivity),pow_one,pow_zero,one_mul]
  linarith only [ht]

end Array
#print axioms budget
#print axioms Array.line_budget
#print axioms Array.line_failure
end ADM.LapseShell
