import SliceBranchBornDetector
import SliceNoiseBase

/-! # Heisenberg effects after a sharp binary branch test -/
noncomputable section
namespace ADM.Slice.Branch
open Pair Resolve
open scoped InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1350000

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype ι] {P A B : Op E} {x y : E} {α β : ℂ} {ε : ℝ}

/-- Effect for the specified branch followed by U and a final measurement. -/
def branchBlock (P : Op E) (U : E ≃ₗᵢ[ℂ] E) (A : Op E) : Op E :=
  P * compress U.toLinearIsometry A * P

/-- Keep the meter outcome and discard the initial binary result. -/
def pinch (P : Op E) (U : E ≃ₗᵢ[ℂ] E) (A : Op E) : Op E :=
  branchBlock P U A + branchBlock (1-P) U A

theorem other_self (hP : IsSelfAdjoint P) : IsSelfAdjoint (1-P) :=
  (show IsSelfAdjoint (1 : Op E) from star_one _).sub hP

omit [CompleteSpace E] in
theorem other_idem (hPP : P*P = P) : (1-P)*(1-P) = 1-P := by
  rw [mul_sub,mul_one,sub_mul,one_mul,hPP,sub_self,sub_zero]

theorem block_born (hP : IsSelfAdjoint P) (U : E ≃ₗᵢ[ℂ] E) (A : Op E) (x : E) :
    born (branchBlock P U A) x = born A (U (P x)) := by
  have hr (y : E) : ⟪x,P y⟫_ℂ = ⟪P x,y⟫_ℂ := (hP.isSymmetric _ _).symm
  rw [born,branchBlock,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hr,
    compress_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem block_self (hP : IsSelfAdjoint P) (U : E ≃ₗᵢ[ℂ] E) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (branchBlock P U A) := by
  rw [branchBlock,IsSelfAdjoint,star_mul,star_mul,show star P = P from hP,
    show star (compress U.toLinearIsometry A) = _ from compress_selfAdjoint U.toLinearIsometry hA,mul_assoc]

theorem block_one (hPP : P*P = P) (U : E ≃ₗᵢ[ℂ] E) : branchBlock P U 1 = P := by
  have hi : compress U.toLinearIsometry 1 = 1 := by
    change (U.toLinearIsometry.toContinuousLinearMap†) ∘L
      U.toLinearIsometry.toContinuousLinearMap = _
    exact U.toLinearIsometry.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp U.norm_map
  rw [branchBlock,hi,mul_one,hPP]

theorem block_commute (hPP : P*P = P) (U : E ≃ₗᵢ[ℂ] E) (A : Op E) :
    Commute (branchBlock P U A) P := by
  show branchBlock P U A * P = P * branchBlock P U A
  rw [branchBlock,mul_assoc _ P P,hPP,← mul_assoc P _ P,← mul_assoc P P,hPP]

theorem pinch_commute (hPP : P*P = P) (U : E ≃ₗᵢ[ℂ] E) (A : Op E) :
    Commute (pinch P U A) P := by
  have h := block_commute (other_idem hPP) U A
  have h' := (Commute.one_right _).sub_right h
  rw [sub_sub_cancel] at h'
  exact (block_commute hPP U A).add_left h'

variable (U : E ≃ₗᵢ[ℂ] E) (D : Detector ι E)

/-- The branch is part of the output. The real meter label is unchanged. -/
def refined (P : Op E) (U : E ≃ₗᵢ[ℂ] E) (D : Detector ι E) (k : Bool × ι) : Op E :=
  branchBlock (if k.1 then P else 1-P) U (D.effect k.2)

theorem refined_commute (hPP : P*P = P) (k : Bool × ι) :
    Commute (refined P U D k) P := by
  rcases k with ⟨b,i⟩
  cases b
  · have h := (Commute.one_right _).sub_right (block_commute (other_idem hPP) U (D.effect i))
    rw [sub_sub_cancel] at h
    exact h
  exact block_commute hPP U (D.effect i)

theorem refined_meter (P : Op E) (i : ι) :
    ∑ b : Bool, refined P U D (b,i) = pinch P U (D.effect i) := by
  rw [Fintype.sum_bool]
  rfl

theorem block_sum (P : Op E) (S : Finset ι) :
    ∑ i ∈ S, branchBlock P U (D.effect i) = branchBlock P U (D.event S) := by
  rw [Detector.event,branchBlock,map_sum,Finset.mul_sum,Finset.sum_mul]
  rfl

theorem refined_branch (hPP : P*P = P) (b : Bool) :
    ∑ i, refined P U D (b,i) = if b then P else 1-P := by
  change ∑ i, branchBlock (if b then P else 1-P) U (D.effect i) = _
  rw [block_sum,Detector.event,D.total,block_one _ U]
  cases b
  · exact other_idem hPP
  exact hPP

def jointDetector (hP : IsSelfAdjoint P) (hPP : P*P=P) (U : E ≃ₗᵢ[ℂ] E)
    (D : Detector ι E) : Detector (Bool × ι) E where
  value k := D.value k.2
  effect := refined P U D
  total := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool,refined_branch U D hPP,refined_branch U D hPP]
    simp
  positive k x := by
    have hs : IsSelfAdjoint (if k.1 then P else 1-P) := by split <;> first | exact hP | exact other_self hP
    change 0 ≤ born (branchBlock _ _ _) _
    rw [block_born hs]
    exact D.positive _ _
  self k := by
    apply block_self _ _ (D.self _)
    split <;> first | exact hP | exact other_self hP

theorem pinch_sum (P : Op E) (S : Finset ι) :
    ∑ i ∈ S, pinch P U (D.effect i) = pinch P U (D.event S) := by
  simp only [pinch,Finset.sum_add_distrib,block_sum]

def pinchDetector (hP : IsSelfAdjoint P) (hPP : P*P=P) (U : E ≃ₗᵢ[ℂ] E)
    (D : Detector ι E) : Detector ι E where
  value := D.value
  effect i := pinch P U (D.effect i)
  total := by
    rw [pinch_sum,Detector.event,D.total,pinch,block_one hPP,block_one (other_idem hPP),
      add_sub_cancel]
  positive i x := by
    rw [pinch,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
    exact add_nonneg ((jointDetector hP hPP U D).positive (true,i) x)
      ((jointDetector hP hPP U D).positive (false,i) x)
  self i := (block_self hP U (D.self i)).add (block_self (other_self hP) U (D.self i))

/-- A distinct postselection event can be chosen on each side. -/
def branchSet (S T : Finset ι) : Finset (Bool × ι) := by
  classical
  exact Finset.univ.filter fun k => k.2 ∈ if k.1 then S else T

theorem branch_event (hP : IsSelfAdjoint P) (hPP : P*P=P) (S T : Finset ι) :
    (jointDetector hP hPP U D).event (branchSet S T) =
      branchBlock P U (D.event S) + branchBlock (1-P) U (D.event T) := by
  classical
  rw [← block_sum,← block_sum,Detector.event,branchSet,Finset.sum_filter,
    Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [jointDetector,refined,↓reduceIte,Bool.false_eq_true,← Finset.sum_filter]
  simp

theorem branch_univ (hP : IsSelfAdjoint P) (hPP : P*P=P) :
    (jointDetector hP hPP U D).event (branchSet Finset.univ ∅) = P := by
  rw [branch_event,Detector.event,Detector.event,D.total,Finset.sum_empty,block_one hPP,
    branchBlock,map_zero,mul_zero,zero_mul,add_zero]

#print axioms block_born
#print axioms pinch_commute
#print axioms refined_branch
#print axioms jointDetector
#print axioms pinchDetector
#print axioms branch_event
end ADM.Slice.Branch
