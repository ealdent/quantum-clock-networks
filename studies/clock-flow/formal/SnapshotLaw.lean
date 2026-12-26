import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Stationary directed weights on a finite set of complete configurations.
The labels d must be conserved on each proposed link. No step time is specified. -/
noncomputable section
namespace ClockFlow.Snapshot
open Finset
variable {I E B : Type*} [Fintype I] {p : I → ℝ} {d : I → E} {b : I → B}
  {w v : I → I → ℝ} {i j k l : I}

structure Law (d : I → E) (p : I → ℝ) (w : I → I → ℝ) : Prop where
  pos : ∀ i j, 0 ≤ w i j
  row : ∀ i, ∑ j, w i j=p i
  col : ∀ j, ∑ i, w i j=p j
  keep : ∀ i j, d i ≠ d j → w i j=0

def still [DecidableEq I] (p : I → ℝ) (i j : I) : ℝ := if i=j then p i else 0

theorem static_law [DecidableEq I] (d : I → E) (h : ∀ i, 0≤p i) : Law d p (still p) := by
  constructor
  · intro i j
    unfold still
    split <;> first | exact h i | exact le_rfl
  · intro i; simp [still]
  · intro j; simp [still]
  intro i j n
  exact if_neg (fun t => n (congrArg d t))

def mean (w f : I → I → ℝ) := ∑ i, ∑ j, w i j*f i j

theorem Law.first (a : Law d p w) (f : I → ℝ) :
    mean w (fun i _ => f i) = ∑ i, p i*f i := by
  simp only [mean,← sum_mul,a.row]

theorem Law.second (a : Law d p w) (f : I → ℝ) :
    mean w (fun _ j => f j) = ∑ j, p j*f j := by
  rw [mean,sum_comm]
  simp only [← sum_mul,a.col]

theorem Law.flip (a : Law d p w) : Law d p (fun i j => w j i) :=
  ⟨fun i j => a.pos j i,a.col,a.row,fun _ _ h => a.keep _ _ (Ne.symm h)⟩

theorem Law.same (a : Law d p w) (n : w i j≠0) : d i=d j :=
  by_contra fun h => n (a.keep _ _ h)

theorem Law.bound (a : Law d p w) (i j : I) : w i j ≤ p i := by
  rw [← a.row i]
  exact single_le_sum (fun k _ => a.pos i k) (mem_univ j)

end ClockFlow.Snapshot
