import Formal.ClockInterveneFrontierKnot

/-! The best worst-case equal-prior decision has an integer cutoff. Choose the last reciprocal level whose cumulative squared multiplicities below it have not exceeded the input count. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
def selected (a b n : ℕ) :=
  n < a ∧ n < b ∧ slope n ≤ (a:ℝ)*b ∧
    (n+1 = a ∨ n+1 = b ∨ (a:ℝ)*b ≤ slope (n+1))

theorem exists_cutoff (a b : ℕ) (p : 0 < a) (q : 0 < b) :
    ∃ n, selected a b n := by
  let s := (range (min a b)).filter fun i => slope i ≤ (a:ℝ)*b
  have z : 0 ∈ s := by simp [s,slope,p,q]
  let n := s.max' ⟨0,z⟩
  have g : n ∈ s := max'_mem _ _
  obtain ⟨r,t⟩ := mem_filter.mp g
  rw [mem_range] at r
  refine ⟨n,by omega,by omega,t,?_⟩
  by_cases w : n+1 < min a b
  · right; right
    by_contra! v
    have y : n+1 ∈ s := mem_filter.mpr ⟨mem_range.mpr w,v.le⟩
    have : n+1 ≤ n := le_max' s _ y
    omega
  omega

variable {a b n : ℕ}
theorem limited (r : n+1 = a ∨ n+1 = b) (x : Cell a b) :
    count (ladder a b) (ladder a b x) ≤ (n:ℝ)+1 := by
  rw [count,length]
  exact_mod_cast (show lengthAt x ≤ n+1 by unfold lengthAt; omega)

theorem chance (p : n < a) (q : n < b) :
    inverse n ≤ curve (ladder a b) (inverse n) := by
  haveI : Nonempty (Fin a) := ⟨⟨n,p⟩⟩
  haveI : Nonempty (Fin b) := ⟨⟨n,q⟩⟩
  let G := ladder a b
  refine le_trans (normalizer G (inverse n)).symm.le ?_
  rw [curve]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
  intro s c
  have u := count_pos G c
  have v : 1 ≤ count G s := by
    unfold count at *
    exact_mod_cast Nat.succ_le_of_lt (show 0 < (band G s).card by exact_mod_cast u)
  exact mul_le_mul_of_nonneg_left (le_min (inv_le n)
    (le_mul_of_one_le_left (inv_pos n).le v)) u.le

def risk [Fintype X] (G : X → ℝ) (α : ℝ) := (1 - curve G α + α)/2

theorem best (r : selected a b n) (α : ℝ) :
    risk (ladder a b) (inverse n) ≤ risk (ladder a b) α := by
  obtain ⟨p,q,u,v⟩ := r
  have a0 : (0:ℝ) < a := Nat.cast_pos.mpr (by omega)
  have b0 : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  have z := at_knot p q
  unfold risk
  rcases le_total (inverse n) α with h|h
  · apply le_of_mul_le_mul_left _ (mul_pos a0 b0)
    linarith only [z,supporting p q α,difference n α (inverse n),
      mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h)]
  by_cases e : n+1 = a ∨ n+1 = b
  · rw [linear_region _ (limited e) h]
    have g := mul_le_mul_of_nonneg_left (chance p q) (show (0:ℝ) ≤ n+1 by positivity)
    rw [factor] at g
    linarith only [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr h),
      congrArg (· * curve (ladder a b) (inverse n)) (factor n)]
  have d : (a:ℝ)*b ≤ slope (n+1) := by tauto
  apply le_of_mul_le_mul_left _ (mul_pos a0 b0)
  linarith only [z,repeat_at n,supporting (n := n+1) (a := a) (b := b) (by omega) (by omega) α,
    difference (n+1) α (inverse n),mul_le_mul_of_nonneg_left d (sub_nonneg.mpr h)]
end Frontier

end ClockNetwork.Intervene.Visibility
