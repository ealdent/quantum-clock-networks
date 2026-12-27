import Formal.ClockInterveneFreshDeferred

/-! Classical uncertainty about the original pointer positions does not defeat independence, even if those positions are correlated with the entire input. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Renew
open Bridge
variable {I J D L : Type}
def definiteBlocks (S : Table (I × A)) :=
  ∀ (b c : I), b ≠ c → ∀ x y, S (b,x) (c,y) = 0

variable [NeZero m] {S : Table (Question m × Question m × A)}
def writeBoth (S : Table (Question m × Question m × A)) :=
  circuit (writer (joined m)) S

theorem split (h : definiteBlocks S) (k : Question m) :
    block (writeBoth S) k = ∑ b, part b (block S b) k := by
  funext ⟨q,x⟩ ⟨w,y⟩
  simp only [sum_apply,part_entry,block,writeBoth,matrix]
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
  rw [sum_eq_single b]
  · simp only [writer,joint_pair]
  · intro c _ e
    simp only [h b c (Ne.symm e),zero_mul,sum_const_zero]
  · simp

theorem fresh_at_each (h : definiteBlocks S) (k : Question m) :
    Fresh (block (writeBoth S) k) (right (block (writeBoth S) k)) := by
  rw [split h k]
  intro q x y
  simp only [block,sum_apply,right,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun b _ => by
    rw [← mul_sum]
    exact per_outcome b (block S b) k q x y

theorem unrecorded (h : definiteBlocks S) :
    right (writeBoth S) = run (pair m) (right S) := by
  funext ⟨q,x⟩ ⟨w,y⟩
  change ∑ k, block (writeBoth S) k (q,x) (w,y) = _
  simp only [split h,sum_apply]
  rw [sum_comm]
  have g (b : Question m) : ∑ k, part b (block S b) k (q,x) (w,y) =
      run (pair m) (block S b) (q,x) (w,y) := by
    simpa only [sum_apply] using congrFun (congrFun (forget b (block S b)) (q,x)) (w,y)
  simp only [g,entry,block,right,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem classical_records [Fintype A] [Fintype O] (h : definiteBlocks S)
    (T : Detector A O) (H K : A → ℝ) (t : ℝ) (z : Question m × O) :
    ∑ k, record T H K t (writeBoth S) (k,z) = play T H K t (right S) z := by
  simp only [early,play,← unrecorded h,trial,Detector.output,weight,applyGate,Pulse.kick,
    right,block,mul_sum,sum_mul,← Complex.re_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm
end Renew
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
