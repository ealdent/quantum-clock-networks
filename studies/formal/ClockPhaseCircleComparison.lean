import Formal.ClockPhaseCircleMoment

/-!
Control a rational test function by comparing divided differences of the Fejér kernel. The recurrence needs only finitely many cosine moments.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCircle
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BandClock (node tick)
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {z : ℝ} {m n k : ℕ} {x u t : ℝ}
variable {v b : J → ℝ}


def divided (u x : ℝ) (n : ℕ) := (kernel u n - kernel x n)/(u-x)

theorem recurrence (h : 1 < u) (t : ℝ) (n : ℕ) :
    divided u (cos t) (n+2) =
      2*u*divided u (cos t) (n+1) - divided u (cos t) n + 2*kernel (cos t) (n+1) := by
  have g := sub_pos.mpr ((cos_le_one t).trans_lt h)
  simp only [divided,kernel]
  field_simp
  ring

def test (w a : I → ℝ) (u : ℝ) (n : ℕ) :=
  ∑ i, w i * divided u (cos (2*a i)) n

theorem evolve (h : 1 < u) (w a : I → ℝ) (n : ℕ) :
    test w a u (n+2) =
      2*u*test w a u (n+1) - test w a u n + 2*average w a (n+1) := by
  simp only [test,recurrence h,average,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem compare (h : 1 < u) (g : ∀ n, n < m → average v b n ≤ average w a n)
    (p : n < m) :
    0 ≤ test w a u n - test v b u n ∧
    test w a u n - test v b u n ≤ test w a u (n+1) - test v b u (n+1) := by
  induction n with
  | zero => simp [test,divided,kernel]
  | succ n ih =>
    obtain ⟨i,j⟩ := ih (by omega)
    have y := i.trans j
    refine ⟨y,?_⟩
    rw [evolve h,evolve h]
    linarith only [mul_nonneg (sub_nonneg.mpr h.le) y,g _ p,j]

theorem polynomial (h : 1 < u) (p : 0 < m) (c : ∑ i, w i = ∑ j, v j)
    (g : ∀ k, 0 < k → k < m → 0 ≤ moment w a k)
    (e : ∀ k, 0 < k → k < m → moment v b k = 0) :
    test v b u m ≤ test w a u m := by
  have f (n : ℕ) (q : n < m) : average v b n ≤ average w a n := by
    rw [exact_mean e q.le,← c]
    exact lower g q.le
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨i,j⟩ := compare h f (Nat.lt_succ_self n)
  exact sub_nonneg.mp (i.trans j)

end ClockNetwork.PhaseCircle
