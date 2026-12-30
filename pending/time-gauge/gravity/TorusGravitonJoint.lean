import TorusGravitonJointLoss
import TorusGravitonJointMoment

/-! # One-copy joint concentration in the physical sector -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Joint
open AntiWick.Infinite (End)
open Sample (Hilbert ev ev_eq ev_real Positive)
open scoped InnerProductSpace ComplexConjugate
variable {K L A : End} {m : ℕ} {x : Hilbert} {y z C ε : ℝ}
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open Finset
open Sample (raw)

/-- At least one of the two calibrated readings has absolute error ≥ ε. -/
def bad (m : ℕ) (y z C ε : ℝ) : Finset (Outcome m) :=
  univ.filter (fun p => ε ≤ |raw m p.1 - y| ∨ ε ≤ |C * raw m p.2 - z|)

@[simp] theorem mem_bad {p : Outcome m} :
    p ∈ bad m y z C ε ↔ ε ≤ |raw m p.1 - y| ∨ ε ≤ |C * raw m p.2 - z| := by
  simp only [bad,mem_filter,mem_univ,true_and]

def failure (K L : End) (m : ℕ) (x : Hilbert) (y z C ε : ℝ) : ℝ :=
  ev x (event K L m (bad m y z C ε))

theorem failure_range (hK : IsSelfAdjoint K) (nK : ‖K‖ ≤ 1)
    (hL : IsSelfAdjoint L) (nL : ‖L‖ ≤ 1) (hKL : Commute K L)
    (m : ℕ) (hx : ‖x‖ = 1) (y z C ε : ℝ) :
    failure K L m x y z C ε ∈ Set.Icc 0 1 := by
  simpa only [failure,hx,one_pow] using
    event_range hK nK hL nL hKL m x (bad m y z C ε)

theorem chebyshev (hK : IsSelfAdjoint K) (nK : ‖K‖ ≤ 1)
    (hL : IsSelfAdjoint L) (nL : ‖L‖ ≤ 1) (hKL : Commute K L)
    (m : ℕ) (x : Hilbert) (y z C : ℝ) (hε : 0 < ε) :
    ε^2 * failure K L m x y z C ε ≤ loss K L m x y z C := by
  let q (p : Outcome m) := (raw m p.1 - y)^2 + (C * raw m p.2 - z)^2
  rw [failure,event_born,Finset.mul_sum]
  refine (sum_le_sum (s:=bad m y z C ε) (g:=fun p => q p * prob K L m x p)
    fun p hp => ?_).trans ?_
  · apply mul_le_mul_of_nonneg_right _ (prob_nonneg hK nK hL nL hKL m x p)
    rcases mem_bad.mp hp with h|h
    · exact (pow_le_pow_left₀ hε.le h 2).trans
        (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))
    · exact (pow_le_pow_left₀ hε.le h 2).trans
        (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ =>
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (prob_nonneg hK nK hL nL hKL m x p)

/-- Valid also for signed readout gains and the degenerate gain C=0. -/
theorem failure_bound_signed (hK : IsSelfAdjoint K) (nK : ‖K‖ ≤ 1)
    (hL : IsSelfAdjoint L) (nL : ‖L‖ ≤ 1) (hKL : Commute K L)
    (hm : 0 < m) (hx : ‖x‖ = 1) (hε : 0 < ε) :
    failure K L m x y z C ε ≤
      (‖K x - (y:ℂ) • x‖^2 + ‖(C:ℂ) • L x - (z:ℂ) • x‖^2 +
        (1 + C^2) / (m:ℝ)) / ε^2 := by
  rw [le_div_iff₀ (by positivity : 0 < ε^2),mul_comm]
  exact (chebyshev hK nK hL nL hKL m x y z C hε).trans (loss_bound hK hL hm hx y z C)

theorem failure_bound (hK : IsSelfAdjoint K) (nK : ‖K‖ ≤ 1)
    (hL : IsSelfAdjoint L) (nL : ‖L‖ ≤ 1) (hKL : Commute K L)
    (hm : 0 < m) (hx : ‖x‖ = 1) (_hC : 0 ≤ C) (hε : 0 < ε) :
    failure K L m x y z C ε ≤
      (‖K x - (y:ℂ) • x‖^2 + ‖(C:ℂ) • L x - (z:ℂ) • x‖^2 +
        (1 + C^2) / (m:ℝ)) / ε^2 :=
  failure_bound_signed hK nK hL nL hKL hm hx hε

/-- Any deterministic decoder can use a prescribed successful region
in the two calibrated coordinates. The event S describes its failures. -/
theorem decoded_bound (hK : IsSelfAdjoint K) (nK : ‖K‖ ≤ 1)
    (hL : IsSelfAdjoint L) (nL : ‖L‖ ≤ 1) (hKL : Commute K L)
    (hm : 0 < m) (hx : ‖x‖ = 1) (hε : 0 < ε) {S : Finset (Outcome m)}
    (hs : ∀ p : Outcome m, |raw m p.1 - y| < ε → |C * raw m p.2 - z| < ε → p ∉ S) :
    ev x (event K L m S) ≤
      (‖K x - (y:ℂ) • x‖^2 + ‖(C:ℂ) • L x - (z:ℂ) • x‖^2 +
        (1 + C^2) / (m:ℝ)) / ε^2 := by
  have sub : S ⊆ bad m y z C ε := by
    intro p hp
    rw [mem_bad]
    exact or_iff_not_imp_left.mpr fun h =>
      le_of_not_gt fun h' => hs p (lt_of_not_ge h) h' hp
  exact (event_mono hK nK hL nL hKL x sub).trans
    (failure_bound_signed hK nK hL nL hKL hm hx hε)

#print axioms failure_range
#print axioms chebyshev
#print axioms failure_bound
#print axioms decoded_bound

end ADM.Quantum.Osgood.Pair.Joint
