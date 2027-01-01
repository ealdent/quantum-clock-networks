import ClockFlow.PartitionUnitary

/-! Use the whole density as a bounded effect, then compare with the
state in which interference between different records has been removed. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

open Recall (effect mass dot_max add_score scale_score)

theorem density_effect (r : GroundRelation.density R) : effect R := by
  refine ⟨r.1.nonneg,?_⟩
  have x : IsSelfAdjoint R := r.1.isHermitian
  rw [CFC.le_one_iff (R:=ℝ) R x,r.1.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i,rfl⟩
  have h := r.2.symm.trans r.1.isHermitian.trace_eq_sum_eigenvalues
  rw [← RCLike.ofReal_sum] at h
  have t : ∑ i, r.1.isHermitian.eigenvalues i=1 := by
    simpa using congrArg Complex.re h.symm
  exact (single_le_sum (f:=r.1.isHermitian.eigenvalues) (fun j _ => r.1.eigenvalues_nonneg j)
    (mem_univ i)).trans_eq t

def inspect (R S : Operator I) := (1/2:ℝ) • (R+(1-S))

theorem legal_test (r : GroundRelation.density R) (s : GroundRelation.density S) :
    effect (inspect R S) := by
  have a := density_effect r
  have b := density_effect s
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  refine ⟨smul_nonneg h (add_nonneg a.1 (sub_nonneg.mpr b.2)),?_⟩
  apply (smul_le_smul_of_nonneg_left (add_le_add a.2 (sub_le_self (1:Operator I) b.1)) h).trans_eq
  module

theorem inspect_stays (r : Commute A R) (s : Commute A S) : Commute A (inspect R S) :=
  (r.add_right ((Commute.one_right A).sub_right s)).smul_right _

theorem inspect_score (b : GroundRelation.density B) (R S : Operator I) :
    dot B (inspect R S)=1/2+(dot B R-dot B S)/2 := by
  rw [inspect,scale_score,add_score,dot_symm B (1-S),dot_sub,dot_symm 1,dot_symm S,
    dot_max,mass,b.2,Complex.one_re]
  ring

theorem inspect_gain (r : GroundRelation.density R) (s : GroundRelation.density S)
    (t : dot S R=dot S S) :
    dot R (inspect R S)=1/2+Tag.weight (R-S)/2 := by
  rw [inspect_score r,Tag.weight,conjTranspose_sub,r.1.isHermitian.eq,s.1.isHermitian.eq]
  change _ = 1/2 + dot (R-S) (R-S)/2
  rw [dot_sub,dot_symm R (R-S),dot_symm S (R-S),dot_sub,dot_sub,dot_symm R S,t]
  ring

end ClockFlow.Partition
