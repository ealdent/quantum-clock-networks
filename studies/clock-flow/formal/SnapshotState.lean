import ClockFlow.SnapshotSwap
import ClockFlow.CalibrateEnergy

/-! A single diagonal mixed state includes both labelled cells.
The exchange can alter every occupied basis configuration while preserving that state. -/
noncomputable section
namespace ClockFlow.Snapshot
open Finset
variable {I E B : Type*} [Fintype I] {p : I → ℝ} {d : I → E} {b : I → B}
  {w v : I → I → ℝ} {i j k l : I}
open Matrix GroundRelation Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable [DecidableEq I] {R : Operator (I × I)} {X Y : Operator I}

def joint (w : I → I → ℝ) : Operator (I × I) :=
  diagonal (fun x => (w x.1 x.2:ℂ))

theorem Law.joint_density (a : Law d p w) (s : ∑ i, p i=1) : density (joint w) := by
  constructor
  · exact PosSemidef.diagonal fun x => Complex.nonneg_iff.mpr ⟨a.pos _ _,rfl⟩
  rw [joint,trace_diagonal,Fintype.sum_prod_type]
  simp only [← Complex.ofReal_sum,a.row,s,Complex.ofReal_one]

theorem joint_fixed (h : unordered w) : channel (turn I) (joint w)=joint w := by
  ext x y : 1
  rw [turn_channel,joint]
  by_cases t : x=y
  · subst y
    rw [diagonal_apply_eq,diagonal_apply_eq]
    exact congrArg Complex.ofReal (h _ _)
  have n : x.swap≠y.swap := fun r => t (by simpa using congrArg Prod.swap r)
  rw [diagonal_apply_ne _ n,diagonal_apply_ne _ t]

theorem joint_stationary (h : unordered w) :
    Commute (1-turn I) (joint w) :=
  (Commute.one_left _).sub_left ((fixed (turn_unit I)).mp (joint_fixed h))

theorem charge (e : I → ℝ) :
    Commute (turn I) (energy (fun x : I × I => e x.1+e x.2)) := by
  apply Commute.symm
  apply energy_test.mpr
  intro x y n
  have a : y.swap=x := by by_contra t; simp [turn,Cells.perm,t] at n
  subst x
  exact add_comm _ _

theorem joint_first (a : Law d p w) (i j : I) :
    ∑ k, joint w (i,k) (j,k)=diagonal (occupations p) i j := by
  by_cases h : i=j
  · subst j
    simp [joint,occupations,← Complex.ofReal_sum,a.row]
  simp [joint,h]

theorem joint_second (a : Law d p w) (i j : I) :
    ∑ k, joint w (k,i) (k,j)=diagonal (occupations p) i j := by
  by_cases h : i=j
  · subst j
    simp [joint,occupations,← Complex.ofReal_sum,a.col]
  simp [joint,h]

end ClockFlow.Snapshot
