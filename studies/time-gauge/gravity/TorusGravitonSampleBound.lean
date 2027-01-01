import TorusGravitonSampleVariance
import TorusGravitonSampleDecoder

/-! # Finite physical POVM and one-copy time-error bounds -/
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

/-- A finite-outcome measurement on the physical subspace. Its effects are bounded
operators with the usual complex Hilbert adjoint. -/
structure IsPOVM {m : ℕ} (E : Fin m → End) : Prop where
  selfadjoint : ∀ k, IsSelfAdjoint (E k)
  positive : ∀ k, Positive (E k)
  total : ∑ k, E k = 1

def measurement (K : End) (n : ℕ) (k : Fin (n+1)) : End := effect K n k.val

theorem povm (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (n : ℕ) :
    IsPOVM (measurement K n) :=
  ⟨fun _ => effect_sa ha _ _,fun _ => effect_pos ha hc _ _,total K n⟩

theorem born (K : End) (n : ℕ) (x : Hilbert) (k : Fin (n+1)) :
    prob K n x k = (⟪x,measurement K n k x⟫_ℂ).re := rfl

/-- The effect for a whole event. -/
def event (K : End) (n : ℕ) (S : Finset (Fin (n+1))) : End :=
  ∑ k ∈ S, measurement K n k

theorem event_born (K : End) (n : ℕ) (x : Hilbert) (S : Finset (Fin (n+1))) :
    ev x (event K n S) = ∑ k ∈ S, prob K n x k := by
  unfold event
  rw [map_sum]
  rfl

theorem event_range (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (n : ℕ) (x : Hilbert)
    (S : Finset (Fin (n+1))) : ev x (event K n S) ∈ Set.Icc 0 (‖x‖^2) := by
  rw [event_born]
  exact ⟨sum_nonneg fun k _ => prob_nonneg ha hc n x k,
    (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      fun k _ _ => prob_nonneg ha hc n x k).trans_eq (prob_sum K n x)⟩

/-- Independent of the input state and the unknown time. -/
def reading (T : ℝ) (n : ℕ) (k : Fin (n+1)) : ℝ := decode T (raw n k)

def bad (T : ℝ) (n : ℕ) (t ε : ℝ) : Finset (Fin (n+1)) :=
  univ.filter (fun k => ε ≤ |reading T n k - t|)

def failure (T : ℝ) (K : End) (n : ℕ) (x : Hilbert) (t ε : ℝ) : ℝ :=
  ev x (event K n (bad T n t ε))

def risk (T : ℝ) (K : End) (n : ℕ) (x : Hilbert) (t : ℝ) : ℝ :=
  ∑ k, (reading T n k - t)^2 * prob K n x k


theorem risk_bound (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hn : 0 < n) (hx : ‖x‖ = 1)
    (ht : |t| ≤ T) : risk T K n x t ≤ Real.cosh T ^ 4 *
      (‖K x - (signal t:ℂ) • x‖^2 + 1/(n:ℝ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (loss_bound ha hn hx (signal t))
    (by positivity : 0 ≤ Real.cosh T ^ 4))
  unfold risk loss
  rw [Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prob_nonneg ha hc n x k)
  have h := pow_le_pow_left₀ (abs_nonneg _) (decode_bound ht (raw n k)) 2
  rwa [sq_abs,mul_pow,sq_abs,← pow_mul] at h

theorem chebyshev (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (T : ℝ) (n : ℕ)
    (x : Hilbert) (t : ℝ) (hε : 0 < ε) :
    ε^2 * failure T K n x t ε ≤ risk T K n x t := by
  rw [failure,event_born,Finset.mul_sum]
  refine (sum_le_sum (s:=bad T n t ε) (g:=fun k => (reading T n k - t)^2 * prob K n x k)
    fun k hk => ?_).trans ?_
  · apply mul_le_mul_of_nonneg_right _ (prob_nonneg ha hc n x k)
    simpa only [sq_abs] using pow_le_pow_left₀ hε.le (mem_filter.mp hk).2 2
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ =>
      mul_nonneg (sq_nonneg _) (prob_nonneg ha hc n x k)

theorem failure_bound (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hn : 0 < n) (hx : ‖x‖ = 1)
    (ht : |t| ≤ T) (hε : 0 < ε) :
    ε^2 * failure T K n x t ε ≤ Real.cosh T ^ 4 *
      (‖K x - (signal t:ℂ) • x‖^2 + 1/(n:ℝ)) :=
  (chebyshev ha hc T n x t hε).trans (risk_bound ha hc hn hx ht)

#print axioms povm
#print axioms event_range
#print axioms risk_bound
#print axioms failure_bound

end Sample
end ADM.Quantum.Osgood.Pair
