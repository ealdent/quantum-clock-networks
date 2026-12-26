import Formal.ClockInterveneContest

/-! Finite repetitions with a quantitative error bound against all competitors in a class. The competitor may generate a single correlated answer sheet. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
variable {I O L : Type} [Fintype I] [Fintype O]
def separated (key : I → L) (p : I → O → ℝ) :=
  ∀ i j, j ≠ i → key j = key i → p i ≠ p j

omit [Fintype I] in
theorem near {key : I → L} {p : I → O → ℝ} (s : ∀ i, Prob (p i))
    (h : separated key p) (i j : I) :
    0 ≤ rival key p i j ∧ rival key p i j < 1 := by
  unfold rival
  split
  · rename_i t
    exact ⟨affinity_nonneg _ _,affinity_strict (s i) (s j) (h i j t.1 t.2)⟩
  exact ⟨le_rfl,zero_lt_one⟩

theorem uniform [Nonempty I] {key : I → L} {p : I → O → ℝ} (s : ∀ i, Prob (p i))
    (h : separated key p) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i j, rival key p i j ≤ r := by
  obtain ⟨⟨i,j⟩,_,k⟩ := exists_max_image univ
    (fun a : I × I => rival key p a.1 a.2) univ_nonempty
  exact ⟨_,(near s h i j).1,(near s h i j).2,fun l m => k (l,m) (mem_univ _)⟩

def rivals (key : I → L) (i : I) := univ.filter (fun j => j ≠ i ∧ key j = key i)

theorem miss {key : I → L} {p : I → O → ℝ} (s : ∀ i, Prob (p i)) {r : ℝ}
    (b : ∀ i j, rival key p i j ≤ r)
    (n : ℕ) (a : 0 < n) (i : I) :
    1 - hit key (sequenceLaw n p) (sequenceLaw n p) i ≤ (rivals key i).card * r^n := by
  apply (one_miss key p s n i).trans
  have t : ∑ j, (rival key p i j)^n =
      ∑ j ∈ rivals key i, (rival key p i j)^n := by
    symm
    refine sum_subset (subset_univ _) fun j _ l => ?_
    have e : ¬ (j ≠ i ∧ key j = key i) := fun h => l (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [rival,if_neg e,zero_pow a.ne']
  rw [t]
  calc
    _ ≤ ∑ _ ∈ rivals key i, r^n := by
      refine sum_le_sum fun j l => pow_le_pow_left₀ ?_ (b i j) n
      rw [rival,if_pos (mem_filter.mp l).2]
      exact affinity_nonneg _ _
    _ = _ := by simp

theorem reliability [Nonempty I] {key : I → L} {p : I → O → ℝ} (s : ∀ i, Prob (p i))
    {r : ℝ} (u : 0 ≤ r) (b : ∀ i j, rival key p i j ≤ r)
    {K : ℕ} (d : ∀ i, (rivals key i).card ≤ K) (n : ℕ) (a : 0 < n) :
    1 - K * r^n ≤ score key (sequenceLaw n p) (sequenceLaw n p) := by
  have q : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [score,le_div_iff₀ q,mul_comm]
  calc
    _ = ∑ _ : I, (1 - (K : ℝ)*r^n) := by simp [mul_sub]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      have x : ((rivals key i).card : ℝ) ≤ K := by exact_mod_cast d i
      linarith [miss s b n a i,mul_le_mul_of_nonneg_right x (pow_nonneg u n)]

theorem repeat_enough {r ε : ℝ} (t : 0 ≤ r) (v : r < 1) (e : 0 < ε) (K : ℕ) :
    ∃ n : ℕ, 0 < n ∧ (K : ℝ)*r^n < ε := by
  have a : 0 < (K : ℝ)+1 := by positivity
  obtain ⟨n,l⟩ := exists_pow_lt_of_lt_one (div_pos e a) v
  refine ⟨n+1,Nat.zero_lt_succ _,?_⟩
  have u := (lt_div_iff₀ a).mp l
  apply lt_of_le_of_lt _ u
  rw [mul_comm (r^n)]
  exact mul_le_mul (by linarith) (pow_le_pow_of_le_one t v.le (Nat.le_succ n))
    (pow_nonneg t _) a.le
end Decision

end ClockNetwork.Intervene.Visibility
