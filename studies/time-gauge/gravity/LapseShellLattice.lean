import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Frequency cubes and the critical mass test

The dimension enters only in this module. A cube far from zero still
has a fixed positive total lower bound at the critical inverse power.
-/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

abbrev Index (d : ℕ) := Fin d → ℕ
variable {d : ℕ}

def next (k : Index d) (i : Fin d) := k + Pi.single i 1
def rank (k : Index d) := ∑ i, k i
def height (k : Index d) : ℝ := (rank k : ℝ) + 1

theorem rank_next (k : Index d) (i : Fin d) :
    rank (next k i) = rank k + 1 := by
  simp [rank,next,Pi.single_apply,Finset.sum_add_distrib]

theorem height_next (k : Index d) (i : Fin d) :
    height (next k i) = height k + 1 := by
  simp [height,rank_next]

theorem height_one (k : Index d) : 1 ≤ height k := by
  unfold height
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem height_pos (k : Index d) : 0 < height k := lt_of_lt_of_le zero_lt_one (height_one k)

theorem extend {p : Index d → Prop} (zero : p 0)
    (step : ∀ k, p k → ∀ i, p (next k i)) (k : Index d) : p k := by
  by_cases h : ∀ i, k i = 0
  · have hk : k = 0 := funext h
    rw [hk]
    exact zero
  push Not at h
  obtain ⟨i,hi⟩ := h
  let m : Index d := Function.update k i (k i - 1)
  have he : k = next m i := by
    funext j
    by_cases hij : j = i
    · subst j
      simp [next,m,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
    · simp [next,m,hij]
  have hlt : rank m < rank k := by rw [he,rank_next]; exact Nat.lt_succ_self _
  exact he.symm ▸ step m (extend zero step m) i
termination_by rank k

def block (d n : ℕ) : Finset (Index d) :=
  Fintype.piFinset fun _ => Finset.Ico n (2*n)

theorem block_card (d n : ℕ) : (block d n).card = n^d := by
  simp [block,Fintype.card_piFinset,Nat.card_Ico,two_mul]

theorem block_height {n : ℕ} (hn : 1 ≤ n) {k : Index d} (hk : k ∈ block d n) :
    height k ≤ ((2:ℝ)*d+1)*n := by
  have hh := Fintype.mem_piFinset.mp hk
  have hb : rank k ≤ ∑ _i : Fin d, 2*n :=
    Finset.sum_le_sum fun i _ => (Finset.mem_Ico.mp (hh i)).2.le
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hb
  have ha : (rank k:ℝ) ≤ d * (2*(n:ℝ)) := by exact_mod_cast hb
  have hc : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold height
  linarith

theorem mass_in_block {d n : ℕ} (hn : 1 ≤ n) {p : Index d → ℝ} {c : ℝ}
    (hp : ∀ k, 0 ≤ p k) (h : ∀ k, c ≤ height k ^ d * p k) :
    c / (2*(d:ℝ)+1)^d ≤ ∑ k ∈ block d n, p k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : ∑ _k ∈ block d n, c ≤ ∑ k ∈ block d n, (((2:ℝ)*d+1)*n)^d * p k :=
    Finset.sum_le_sum fun k hk => (h k).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (height_pos k).le (block_height hn hk) d) (hp k))
  rw [Finset.sum_const,nsmul_eq_mul,block_card,Nat.cast_pow,←Finset.mul_sum,
    mul_pow,mul_comm _ ((n:ℝ)^d),mul_assoc] at hh
  rw [div_le_iff₀' (by positivity)]
  exact le_of_mul_le_mul_left hh (by positivity)

theorem critical {d : ℕ} (hd : 0 < d) {p : Index d → ℝ} {c : ℝ} (hc : 0 < c)
    (hp : ∀ k, 0 ≤ p k) (h : ∀ k, c ≤ height k ^ d * p k) :
    ¬ Summable p := by
  intro hs
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp hs (c / (2*(d:ℝ)+1)^d) (by positivity)
  let j : Fin d := ⟨0,hd⟩
  let n := s.sup (fun k => k j) + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have he : Disjoint (block d n) s := by
    refine Finset.disjoint_left.mpr fun k hk hks => ?_
    have hl : n ≤ k j := (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hk j)).1
    exact (Nat.not_succ_le_self _) (hl.trans (Finset.le_sup (f:=fun k => k j) hks))
  specialize hs _ he
  rw [Real.norm_eq_abs] at hs
  exact ((mass_in_block hn hp h).trans (le_abs_self _)).not_gt hs

#print axioms extend
#print axioms mass_in_block
#print axioms critical
end ADM.LapseShell
