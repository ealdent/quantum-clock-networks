import TorusGravitonSampleEffects

/-! # The first two moments of the single-copy detector -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000
open AntiWick.Infinite (neutral End)
namespace Sample
variable {K : AntiWick.Infinite.End} {x : Hilbert} {n : ℕ} {T t ε y : ℝ}

open Finset

private theorem marker (K : End) (n k : ℕ) :
    (k+1) • effect K (n+1) (k+1) = (n+1) • (yes K * effect K n k) := by
  have ch : (n+1).choose (k+1)*(k+1) = n.choose k*(n+1) :=
    (Nat.succ_mul_choose_eq n k).symm.trans (Nat.mul_comm _ _)
  simp only [effect,Nat.add_sub_add_right,nsmul_eq_mul',pow_succ' (yes K) k,
    mul_assoc,← Nat.cast_mul,ch]

theorem first_range (K : End) (n : ℕ) :
    ∑ k ∈ range (n+1), k • effect K n k = n • yes K := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ',zero_nsmul,add_zero]
    simp_rw [marker]
    rw [← smul_sum,← Finset.mul_sum,total_range,mul_one]

theorem factorial_range (K : End) (n : ℕ) :
    ∑ k ∈ range (n+1), (k-1) • (k • effect K n k) = (n-1) • (n • (yes K)^2) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ',zero_nsmul,add_zero]
    have he (k : ℕ) : k • ((n+1) • (yes K * effect K n k)) =
        (n+1) • (yes K * (k • effect K n k)) := by
      rw [smul_comm k (n+1),nsmul_eq_mul' _ k,nsmul_eq_mul' _ k,mul_assoc]
    simp only [Nat.add_sub_cancel,marker,he]
    rw [← smul_sum,← Finset.mul_sum,first_range,smul_comm n (n+1)]
    simp only [nsmul_eq_mul',sq,mul_assoc]

#print axioms first_range
#print axioms factorial_range

/-- Born probability for this effect when the input vector has norm one. -/
def prob (K : End) (n : ℕ) (x : Hilbert) (k : Fin (n+1)) :=
  ev x (effect K n k.val)

theorem prob_nonneg (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (n : ℕ) (x : Hilbert)
    (k : Fin (n+1)) : 0 ≤ prob K n x k := effect_pos ha hc _ _ x

theorem prob_sum (K : End) (n : ℕ) (x : Hilbert) :
    ∑ k, prob K n x k = ‖x‖^2 := by
  unfold prob
  rw [← map_sum,total,ev_one]

theorem prob_first (K : End) (n : ℕ) (x : Hilbert) :
    ∑ k : Fin (n+1), (k.val:ℝ)*prob K n x k = n * ev x (yes K) := by
  have h : ∑ k : Fin (n+1), k.val • effect K n k.val = n • yes K := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k • effect K n k),first_range]
  have he := congrArg (ev x) h
  simp only [map_sum,map_nsmul] at he
  simpa only [prob,nsmul_eq_mul] using he

theorem prob_second (K : End) {n : ℕ} (hn : 0 < n) (x : Hilbert) :
    ∑ k : Fin (n+1), (k.val:ℝ)^2*prob K n x k =
      ((n:ℝ)-1)*(n * ev x (yes K ^ 2)) + n * ev x (yes K) := by
  have h : ∑ k : Fin (n+1), (k.val-1) • (k.val • effect K n k.val) =
      (n-1) • (n • (yes K)^2) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (k-1) • (k • effect K n k)),factorial_range]
  have he := congrArg (ev x) h
  simp only [map_sum,map_nsmul] at he
  simp only [nsmul_eq_mul,Nat.cast_sub hn,Nat.cast_one] at he
  rw [← he,← prob_first,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold prob
  by_cases h0 : k.val = 0
  · simp [h0]
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0),Nat.cast_one]
  ring

#print axioms prob_first
#print axioms prob_second

end Sample
end ADM.Quantum.Osgood.Pair
