import ClockFlow.SnapshotContact

/-! Sharp outcomes on the same register across the exchange recover
exactly the weights of a stationary joint state, for every pair of labels. -/
noncomputable section
namespace ClockFlow.Snapshot
open Finset
variable {I E B : Type*} [Fintype I] {p : I → ℝ} {d : I → E} {b : I → B}
  {w v : I → I → ℝ} {i j k l : I}
open Matrix GroundRelation Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable [DecidableEq I] {R : Operator (I × I)} {X Y : Operator I}

def readout (i : I) : Operator I :=
  diagonal (fun j => if j=i then 1 else 0)

omit [Fintype I] in
theorem readout_adj (i : I) : (readout i)ᴴ=readout i := by
  ext j k : 1
  by_cases t : j=k
  · subst k; simp [readout]
  simp [readout,t,Ne.symm t]

theorem readout_square (i : I) : readout i*readout i=readout i := by
  rw [readout,diagonal_mul_diagonal]
  congr 1
  funext k
  by_cases h : k=i <;> simp [h]

theorem readout_total (I : Type*) [Fintype I] [DecidableEq I] :
    ∑ i : I, (readout i)ᴴ*readout i=1 := by
  simp only [readout_adj,readout_square]
  ext j k : 1
  by_cases t : j=k
  · subst k; simp [Matrix.sum_apply,readout]
  simp [Matrix.sum_apply,readout,t]

theorem two_reads (w : I → I → ℝ) (i j : I) :
    trace (channel (twice (readout i) (readout j)) (joint w))=(w i j:ℂ) := by
  rw [records,readout_adj,readout_adj,readout_square,readout_square,
    Matrix.trace,Fintype.sum_prod_type]
  simp [joint,readout,kroneckerMap_apply,mul_ite]

theorem active_or_static (a : Law d p w) (u : unordered w) (s : ∑ i, p i=1) :
    density (joint w) ∧ Commute (1-turn I) (joint w) ∧
    channel (turn I) (joint w)=joint w ∧
    ∀ i j, trace (channel (twice (readout i) (readout j)) (joint w)) =
      joint w (i,j) (i,j) := by
  refine ⟨a.joint_density s,joint_stationary u,joint_fixed u,?_⟩
  intro i j
  rw [two_reads,joint,diagonal_apply_eq]

end ClockFlow.Snapshot
