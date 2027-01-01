import TorusGravitonSampleBound
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fin.Rev

/-! # The scalar response of a binomial sign decision at the threshold -/
noncomputable section
namespace ADM.Slice.Branch.Vote
open Quantum Quantum.Osgood.Pair Quantum.AntiWick.Infinite
open Finset
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1350000

variable {K : AntiWick.Infinite.End} {n : ℕ}

/-- Assign a tie to the first branch, matching the sharp projection. -/
def nonnegative (n : ℕ) : Finset (Fin (n+1)) :=
  univ.filter fun k => 0 ≤ Sample.raw n k

def mass (n : ℕ) (k : Fin (n+1)) (x : ℝ) : ℝ :=
  n.choose k.val • (((1/2:ℝ)*(1+x))^k.val * ((1/2:ℝ)*(1-x))^(n-k.val))

def probability (n : ℕ) : ℝ → ℝ := ∑ k ∈ nonnegative n, mass n k

theorem mass_continuous (n : ℕ) (k : Fin (n+1)) : Continuous (mass n k) := by
  unfold mass
  simp only [nsmul_eq_mul]
  fun_prop

theorem probability_continuous (n : ℕ) : Continuous (probability n) := by
  rw [show probability n = fun x => ∑ k ∈ nonnegative n, mass n k x by
    funext x; rw [probability,Finset.sum_apply]]
  exact continuous_finset_sum _ fun k _ => mass_continuous n k

private theorem total (n : ℕ) (x : ℝ) : ∑ k, mass n k x = 1 := by
  let a := (1/2:ℝ)*(1+x)
  let b := (1/2:ℝ)*(1-x)
  change ∑ k : Fin (n+1), n.choose k.val • (a^k.val*b^(n-k.val)) = 1
  rw [Fin.sum_univ_eq_sum_range (fun k => n.choose k • (a^k*b^(n-k)))]
  simp only [nsmul_eq_mul']
  rw [← add_pow,show a+b=1 by unfold a b; ring,one_pow]

private theorem mass_nonneg {x : ℝ} (hx : |x| ≤ 1) (k : Fin (n+1)) :
    0 ≤ mass n k x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  have hp : 0 ≤ 1+x := by linarith
  have hm : 0 ≤ 1-x := by linarith
  unfold mass
  rw [nsmul_eq_mul]
  positivity

theorem probability_range (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ probability n x ∧ probability n x ≤ 1 := by
  rw [probability,Finset.sum_apply]
  exact ⟨sum_nonneg fun k _ => mass_nonneg hx k,
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => mass_nonneg hx k)).trans_eq
      (total n x)⟩

private theorem accept_iff (hn : 0 < n) (k : Fin (n+1)) :
    0 ≤ Sample.raw n k ↔ n ≤ 2*k.val := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [Sample.raw,sub_nonneg,le_div_iff₀ hp,one_mul]
  norm_cast

theorem interior (hn : 0 < n) {x : ℝ} (hx : |x| < 1) :
    0 < probability n x ∧ probability n x < 1 := by
  have hp : ∀ k : Fin (n+1), 0 < mass n k x := by
    intro k
    have hb : (0:ℝ) < n.choose k.val := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
    have hu : 0 < 1+x := by linarith only [(abs_lt.mp hx).1]
    have hv : 0 < 1-x := by linarith only [(abs_lt.mp hx).2]
    rw [mass,nsmul_eq_mul]
    positivity
  rw [probability,Finset.sum_apply]
  constructor
  · refine sum_pos (fun k _ => hp k) ⟨Fin.last n,?_⟩
    simp only [nonnegative,mem_filter,mem_univ,true_and,accept_iff hn,Fin.val_last]
    omega
  · rw [← total n x,← Finset.sum_add_sum_compl (nonnegative n)]
    refine lt_add_of_pos_right _ (sum_pos (fun k _ => hp k) ⟨0,?_⟩)
    simp only [mem_compl,nonnegative,mem_filter,mem_univ,true_and,accept_iff hn,Fin.val_zero]
    omega

private theorem zero_mass (k : Fin (n+1)) :
    mass n k 0 = (n.choose k.val : ℝ) / 2^n := by
  rw [mass,nsmul_eq_mul,add_zero,sub_zero,mul_one,← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt),div_pow,one_pow,mul_one_div]

private theorem zero_rev (k : Fin (n+1)) : mass n k.rev 0 = mass n k 0 := by
  rw [zero_mass,zero_mass,Fin.val_rev,Nat.succ_sub_succ_eq_sub,
    Nat.choose_symm (Nat.le_of_lt_succ k.isLt)]

private def tie (n : ℕ) : ℝ :=
  ∑ k : Fin (n+1), if n = 2*k.val then mass n k 0 else 0

private theorem doubled (hn : 0 < n) : 2 * probability n 0 = 1 + tie n := by
  have h : probability n 0 = ∑ k : Fin (n+1),
      if n ≤ 2*k.val then mass n k 0 else 0 := by
    simp only [probability,Finset.sum_apply,nonnegative,Finset.sum_filter,accept_iff hn]
  have hr : probability n 0 = ∑ k : Fin (n+1),
      if n ≤ 2*k.rev.val then mass n k.rev 0 else 0 :=
    h.trans (Equiv.sum_comp Fin.revPerm (fun k : Fin (n+1) =>
      if n ≤ 2*k.val then mass n k 0 else 0)).symm
  rw [two_mul]
  nth_rw 1 [h]
  rw [hr,← total n 0,tie,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [zero_rev,Fin.val_rev,Nat.succ_sub_succ_eq_sub]
  split_ifs <;> first | omega | ring

private theorem tie_range (hn : 0 < n) : 0 ≤ tie n ∧ tie n ≤ 1/2 := by
  unfold tie
  by_cases h : ∃ k : Fin (n+1), n = 2*k.val
  · obtain ⟨k,hk⟩ := h
    rw [sum_eq_single_of_mem k (mem_univ _) (by
      intro j _ hj
      exact if_neg (by intro he; exact hj (Fin.ext (by omega)))),
      if_pos hk,zero_mass]
    refine ⟨by positivity,?_⟩
    cases n with
    | zero => omega
    | succ m =>
      have hl : ((m+1).choose k.val : ℝ) ≤ 2^m := by
        exact_mod_cast Nat.choose_succ_le_two_pow m k.val
      rw [div_le_iff₀ (by positivity),pow_succ]
      linarith only [hl]
  push_neg at h
  simp [h]

theorem at_zero (hn : 0 < n) : 1/2 ≤ probability n 0 ∧ probability n 0 ≤ 3/4 := by
  obtain ⟨h₁,h₂⟩ := tie_range hn
  constructor <;> linarith only [doubled hn,h₁,h₂]

theorem at_zero_odd (hn : Odd n) : probability n 0 = 1/2 := by
  obtain ⟨m,hm⟩ := hn
  have h (k : Fin (n+1)) : n ≠ 2*k.val := by omega
  have hz : tie n = 0 := by simp [tie,h]
  linarith only [doubled (n:=n) (by omega),hz]

private theorem at_minus_one (hn : 0 < n) : probability n (-1) = 0 := by
  rw [probability,Finset.sum_apply]
  apply sum_eq_zero
  intro k hk
  have hk' := (accept_iff hn k).mp (mem_filter.mp hk).2
  have hpos : k.val ≠ 0 := by omega
  rw [mass,add_neg_cancel,mul_zero,zero_pow hpos,zero_mul,smul_zero]

private theorem at_one (hn : 0 < n) : probability n 1 = 1 := by
  rw [probability,Finset.sum_apply,sum_eq_single_of_mem (Fin.last n)]
  · rw [mass,Fin.val_last,Nat.choose_self,one_smul,Nat.sub_self,pow_zero,mul_one,
      show (1/2:ℝ)*(1+1)=1 by norm_num,one_pow]
  · simp only [nonnegative,mem_filter,mem_univ,true_and,accept_iff hn,Fin.val_last]
    omega
  · intro k _ hk
    have hl : n-k.val ≠ 0 := by
      have hn' : k.val ≠ n := by intro h; exact hk (Fin.ext h)
      omega
    rw [mass,sub_self,mul_zero,zero_pow hl,mul_zero,smul_zero]


theorem endpoints (hn : 0 < n) {x : ℝ} (hx : x ^ 2 = 1) :
    probability n x ^ 2 = probability n x := by
  rcases sq_eq_one_iff.mp hx with rfl | rfl
  · rw [at_one hn,one_pow]
  · rw [at_minus_one hn,zero_pow (by decide : 2 ≠ 0)]

#print axioms endpoints
#print axioms at_zero
#print axioms at_zero_odd
#print axioms probability_range
#print axioms interior
end ADM.Slice.Branch.Vote
