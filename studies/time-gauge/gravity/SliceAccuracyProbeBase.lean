import SliceAccuracyBase
import SliceAccuracyFinite
import SliceLaunchSpot
import SliceConeRead

/-! # Coefficient rows of the three physical sine pulses -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair Cone
open Sample.Binary (coord cross site inclined probe)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {z : Jet}

/-- A single common surface jet, one of the three physical pulses, and
an outgoing linear reading of the ambient event. -/
structure Test (F : ι → Frame) where
  z : Jet
  hz : z ∈ Multi.common F
  k : Fin 3
  m : V →L[ℝ] ℝ

def raw (T : Test F) : Row ι := fun p =>
  T.m (T.z.2 (cross (F p.2) (F p.1) T.z (coord T.k))) -
  T.m (T.z.2 ((F p.2).up T.z (coord T.k)))

def directed (_hz : z ∈ Multi.common F) (l : Cov) (m : V →L[ℝ] ℝ) : Row ι := fun p =>
  m (z.2 (cross (F p.2) (F p.1) z l)) - m (z.2 ((F p.2).up z l))

theorem raw_diag (T : Test F) (i : ι) : raw T (i,i) = 0 := by
  simp only [raw,cross,(F i).unit _ (T.hz i),neg_neg,one_smul,sub_self]

theorem directed_eq (hz : z ∈ Multi.common F) (l : Cov) (m : V →L[ℝ] ℝ) :
    directed hz l m =
      ∑ k, l (TorusSpace.axis k) • raw (⟨z,hz,k,m⟩ : Test F) := by
  funext p
  conv_lhs => rw [Cone.expand l]
  simp only [directed,raw,Finset.sum_apply,Pi.smul_apply,cross,map_sum,map_smul,
    Finset.smul_sum,mul_sub,Finset.sum_sub_distrib,smul_eq_mul,mul_left_comm]

theorem directed_mem (hz : z ∈ Multi.common F) (l : Cov) (m : V →L[ℝ] ℝ) :
    directed hz l m ∈ Submodule.span ℝ (Set.range (raw (F:=F))) := by
  rw [directed_eq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ <|
    Submodule.subset_span (Set.mem_range_self (⟨z,hz,k,m⟩ : Test F))

#print axioms raw_diag
#print axioms directed_eq
#print axioms directed_mem
end ADM.Slice.Accuracy
