import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Formal.ClockInterveneFrontierGrowth

/-! Sharp large-d error including the leading constant. Any choice at a tie gives the same answer. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
open Filter Topology

def optimum (d n : ℕ) := risk (ladder d d) (inverse n)

theorem ratio {d n : ℕ} (h : n < d) :
    optimum d n / inverse n =
      (1 + (1-inverse n ^ 2)/(3*((d:ℝ)^2 * inverse n ^ 3)))/2 := by
  have p : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [optimum,value h h,inverse]
  field_simp

theorem risk_nonneg {d n : ℕ} (h : n < d) : 0 ≤ optimum d n := by
  rw [optimum,value h h]
  have : (0:ℝ) ≤ ((n:ℝ)+1)^2-1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have := inv_pos n
  positivity

variable {n : ℕ → ℕ}

theorem scaled_risk (h : ∀ d, 0 < d → selected d d (n d)) :
    Tendsto (fun d => optimum d (n d) / inverse (n d)) atTop (𝓝 (3/4)) := by
  have l : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have v := (l.add ((l.sub ((shrinking h).pow 2)).div
    ((scaled_size h).const_mul 3) (by norm_num))).div_const 2
  convert v.congr' _ using 1
  · norm_num
  filter_upwards [eventually_gt_atTop 0] with d p
  exact (ratio (h d p).1).symm

theorem cubic (h : ∀ d, 0 < d → selected d d (n d)) :
    Tendsto (fun d : ℕ => (d:ℝ)^2 * optimum d (n d)^3) atTop (𝓝 (9/32)) := by
  have t := (scaled_size h).mul ((scaled_risk h).pow 3)
  convert t.congr' _ using 1
  · norm_num
  filter_upwards with d
  have := inv_pos (n d)
  field_simp

theorem asymptotic (h : ∀ d, 0 < d → selected d d (n d)) :
    Tendsto (fun d : ℕ => (d:ℝ) ^ ((2:ℝ)/3) * optimum d (n d)) atTop
      (𝓝 (((9:ℝ)/32) ^ ((3:ℝ)⁻¹))) := by
  apply ((cubic h).rpow_const (p := (3:ℝ)⁻¹) (Or.inl (by norm_num))).congr'
  filter_upwards [eventually_gt_atTop 0] with d p
  have q := risk_nonneg (h d p).1
  rw [Real.mul_rpow (sq_nonneg _) (pow_nonneg q _),
    ← Real.rpow_natCast_mul (Nat.cast_nonneg d),
    show (3:ℝ)⁻¹ = ((↑(3:ℕ):ℝ))⁻¹ by norm_num,Real.pow_rpow_inv_natCast q (by decide)]
  norm_num [div_eq_mul_inv]

theorem attainable :
    ∃ n : ℕ → ℕ, (∀ d, 0 < d → selected d d (n d)) ∧
      Tendsto (fun d : ℕ => (d:ℝ) ^ ((2:ℝ)/3) * optimum d (n d)) atTop
        (𝓝 (((9:ℝ)/32) ^ ((3:ℝ)⁻¹))) := by
  have h : ∀ d, ∃ n, 0 < d → selected d d n := by
    intro d
    by_cases p : 0 < d
    · obtain ⟨n,t⟩ := exists_cutoff _ _ p p
      exact ⟨n,fun _ => t⟩
    exact ⟨0,fun t => (p t).elim⟩
  choose n u using h
  exact ⟨n,u,asymptotic u⟩
end Frontier

end ClockNetwork.Intervene.Visibility
