import TorusGravitonArrayPOVM

/-! # Sum of the coordinate mean square errors, with arbitrary selected coordinates -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.ArrayMeter
open AntiWick.Infinite (End)
open Sample (Hilbert ev ev_eq Positive raw)
open Finset
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : ι → End} {m : ℕ} {x : Hilbert} {η : ℝ}

theorem marginal_average (K : ι → End) (m : ℕ) (x : Hilbert) (i : ι) (f : Fin (m+1) → ℝ) :
    ∑ p : Outcome ι m, f (p i) * prob K m x p =
      ∑ k, f k * Sample.prob (K i) m x k := by
  rw [← Finset.sum_fiberwise univ (fun p : Outcome ι m => p i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← prob_marginal K m x i k,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

def loss (K : ι → End) (m : ℕ) (x : Hilbert) (y : ι → ℝ) (S : Finset ι) :=
  ∑ p : Outcome ι m, (∑ i ∈ S, (raw m (p i) - y i)^2) * prob K m x p

theorem loss_split (K : ι → End) (m : ℕ) (x : Hilbert) (y : ι → ℝ) (S : Finset ι) :
    loss K m x y S = ∑ i ∈ S, Sample.loss (K i) m x (y i) := by
  simp only [loss,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => marginal_average K m x i (fun k => (raw m k - y i)^2)

theorem loss_eq (hK : ∀ i, IsSelfAdjoint (K i)) (hm : 0 < m) (x : Hilbert)
    (y : ι → ℝ) (S : Finset ι) :
    loss K m x y S = ∑ i ∈ S, (‖K i x - (y i:ℂ) • x‖^2 +
      (‖x‖^2 - ‖K i x‖^2)/(m:ℝ)) := by
  rw [loss_split]
  exact sum_congr rfl fun i _ => Sample.loss_eq (hK i) hm x (y i)

theorem loss_le (hK : ∀ i, IsSelfAdjoint (K i)) (hm : 0 < m) (x : Hilbert)
    (y : ι → ℝ) (S : Finset ι) :
    loss K m x y S ≤ (∑ i ∈ S, ‖K i x - (y i:ℂ) • x‖^2) +
      (S.card:ℝ) * ‖x‖^2 / (m:ℝ) := by
  rw [loss_eq hK hm,Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun i (_ : i ∈ S) => sub_le_self (‖x‖^2) (sq_nonneg ‖K i x‖)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]

theorem loss_bound (hK : ∀ i, IsSelfAdjoint (K i)) (hm : 0 < m) (hx : ‖x‖ = 1)
    (y : ι → ℝ) (S : Finset ι) :
    loss K m x y S ≤ (∑ i ∈ S, ‖K i x - (y i:ℂ) • x‖^2) + S.card / (m:ℝ) := by
  simpa only [hx,one_pow,mul_one] using loss_le hK hm x y S

#print axioms marginal_average
#print axioms loss_split
#print axioms loss_eq
#print axioms loss_le
#print axioms loss_bound

end ADM.Quantum.Osgood.Pair.ArrayMeter
