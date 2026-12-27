import Formal.ClockInterveneFrontierSix

/-! For two d-level sources the optimal reciprocal cutoff vanishes, and its cube times the cell count tends to 2/3. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
open Filter Topology

theorem square_bracket {d n : ℕ} (a : selected d d n) :
    slope n ≤ (d:ℝ)^2 ∧ (d:ℝ)^2 ≤ slope (n+1) := by
  refine ⟨by simpa [pow_two] using a.2.2.1, ?_⟩
  have j : (d:ℝ)^2 ≤ slope d := by
    unfold slope
    linarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) d) 3, Nat.cast_nonneg (α:=ℝ) d]
  rcases a.2.2.2 with h|h|h
  · rwa [h]
  · rwa [h]
  simpa [pow_two] using h

theorem ends (n : ℕ) :
    slope n * inverse n ^ 3 = 2/3 - inverse n + inverse n ^ 2 / 3 ∧
    slope (n+1) * inverse n ^ 3 = 2/3 + inverse n + inverse n ^ 2 / 3 := by
  unfold slope inverse
  push_cast
  constructor <;> field_simp <;> ring

variable {n : ℕ → ℕ}

theorem shrinking (h : ∀ d, 0 < d → selected d d (n d)) :
    Tendsto (fun d => inverse (n d)) atTop (𝓝 0) := by
  have hu : Tendsto n atTop atTop := by
    refine tendsto_atTop.mpr fun t => ?_
    filter_upwards [eventually_gt_atTop (3*(t+1)^3)] with d hd
    by_contra! p
    have q := (square_bracket (h d (by omega))).2
    have w : (d:ℝ) ≤ (d:ℝ)^2 := by
      have : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      nlinarith
    have x : slope (n d+1) ≤ slope t := by
      have r : ((n d:ℝ)+1) ≤ (t:ℝ) := by exact_mod_cast p
      unfold slope
      push_cast
      gcongr
    have l : (3:ℝ)*(t+1)^3 < d := by exact_mod_cast hd
    unfold slope at x
    nlinarith [w.trans (q.trans x),Nat.cast_nonneg (α:=ℝ) t,
      mul_nonneg (sq_nonneg (t:ℝ)) (Nat.cast_nonneg (α:=ℝ) t)]
  have hv : Tendsto (fun d => (n d:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun d => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hu)
  exact tendsto_inv_atTop_zero.comp hv

theorem scaled_size (h : ∀ d, 0 < d → selected d d (n d)) :
    Tendsto (fun d : ℕ => (d:ℝ)^2 * inverse (n d)^3) atTop (𝓝 (2/3)) := by
  have u := shrinking h
  have v := (u.pow 2).div_const (3:ℝ)
  have t : Tendsto (fun _ : ℕ => (2:ℝ)/3) atTop (𝓝 (2/3)) := tendsto_const_nhds
  have l := (t.sub u).add v
  have r := (t.add u).add v
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero,add_zero] at l r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l r
  · filter_upwards [eventually_gt_atTop 0] with d hd
    rw [← (ends (n d)).1]
    exact mul_le_mul_of_nonneg_right (square_bracket (h d hd)).1
      (pow_nonneg (inv_pos _).le _)
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [← (ends (n d)).2]
  exact mul_le_mul_of_nonneg_right (square_bracket (h d hd)).2
    (pow_nonneg (inv_pos _).le _)
end Frontier

end ClockNetwork.Intervene.Visibility
