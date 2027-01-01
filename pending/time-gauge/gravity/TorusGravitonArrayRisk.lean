import TorusGravitonArrayLoss

/-! # Joint error bound for selected coordinates and arbitrary outcome events -/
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

variable (hK : ∀ i, IsSelfAdjoint (K i)) (nK : ∀ i, ‖K i‖ ≤ 1)
  (cK : Pairwise (fun i j => Commute (K i) (K j)))

include hK nK cK

/-- A sum of marginal second moments bounds every event on which
at least one of the selected coordinates misses the target. -/
theorem chebyshev (m : ℕ) (x : Hilbert) (y : ι → ℝ) (hη : 0 < η)
    (J : Finset ι) {S : Finset (Outcome ι m)}
    (hs : ∀ p ∈ S, ∃ i ∈ J, η ≤ |raw m (p i) - y i|) :
    η^2 * ev x (event K m S) ≤ loss K m x y J := by
  let q (p : Outcome ι m) := ∑ i ∈ J, (raw m (p i) - y i)^2
  rw [event_born,Finset.mul_sum]
  refine (sum_le_sum (s:=S) (g:=fun p => q p * prob K m x p) fun p hp => ?_).trans ?_
  · obtain ⟨i,hi,he⟩ := hs p hp
    refine mul_le_mul_of_nonneg_right ?_ (prob_nonneg hK nK cK m x p)
    have h := pow_le_pow_left₀ hη.le he 2
    rw [sq_abs] at h
    exact h.trans (Finset.single_le_sum (f:=fun j => (raw m (p j)-y j)^2)
      (fun _ _ => sq_nonneg _) hi)
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun p _ _ =>
      mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (prob_nonneg hK nK cK m x p)

theorem event_bound (hm : 0 < m) (x : Hilbert) (y : ι → ℝ) (hη : 0 < η)
    (J : Finset ι) {S : Finset (Outcome ι m)}
    (hs : ∀ p ∈ S, ∃ i ∈ J, η ≤ |raw m (p i) - y i|) :
    ev x (event K m S) ≤
      ((∑ i ∈ J, ‖K i x - (y i:ℂ) • x‖^2) + (J.card:ℝ) * ‖x‖^2 / (m:ℝ)) / η^2 := by
  rw [le_div_iff₀ (by positivity : 0 < η^2),mul_comm]
  exact (chebyshev hK nK cK m x y hη J hs).trans (loss_le hK hm x y J)

theorem subset_bound (hm : 0 < m) (hx : ‖x‖ = 1) (y : ι → ℝ) (hη : 0 < η)
    (J : Finset ι) {S : Finset (Outcome ι m)}
    (hs : ∀ p ∈ S, ∃ i ∈ J, η ≤ |raw m (p i) - y i|) :
    ev x (event K m S) ≤
      ((∑ i ∈ J, ‖K i x - (y i:ℂ) • x‖^2) + J.card / (m:ℝ)) / η^2 := by
  simpa only [hx,one_pow,mul_one] using event_bound hK nK cK hm x y hη J hs

#print axioms chebyshev
#print axioms event_bound
#print axioms subset_bound

end ADM.Quantum.Osgood.Pair.ArrayMeter
