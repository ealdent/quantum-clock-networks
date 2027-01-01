import SliceAccuracyBase

/-! # Hölder control uniform over all complex Hilbert fibers -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Accuracy
open Pair Cone
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {i j : ι} {S T : Finset ι} {r a b : ι → ℝ}
  {z : Jet} {F : ι → Frame} {i₀ : ι} {h : ℝ}

/-- All tested residuals are bounded in operator norm. -/
def Fits (R : Set (Row ι)) (D : Device ι) (δ : ℝ) :=
  ∀ x ∈ R, ‖action D.effect x‖ ≤ δ

/-- k losses of a square root. The constant precedes the device quantifier. -/
def cost (k : ℕ) (t : ℝ) := t ^ (2^k : ℕ)

def Controlled (R : Set (Row ι)) (k : ℕ) : Submodule ℝ (Row ι) where
  carrier := {x | ∃ C : ℝ, 0 < C ∧ ∀ (D : Device ι) (t : ℝ), 0 < t → t ≤ 1 →
    Fits R D (cost k t) → ‖action D.effect x‖ ≤ C*t}
  zero_mem' := by
    refine ⟨1,one_pos,?_⟩
    intro D t ht _ _
    simpa using ht.le
  add_mem' := by
    rintro x y ⟨C,hC,hx⟩ ⟨B,hB,hy⟩
    refine ⟨C+B,add_pos hC hB,?_⟩
    intro D t ht hu hm
    rw [map_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hx D t ht hu hm) (hy D t ht hu hm))
  smul_mem' := by
    rintro c x ⟨C,hC,hx⟩
    refine ⟨‖c‖*C+1,by positivity,?_⟩
    intro D t ht hu hm
    rw [map_smul,norm_smul,add_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hx D t ht hu hm) (norm_nonneg c)).trans
      (le_add_of_nonneg_right (by positivity))

variable {R : Set (Row ι)} {k n : ℕ} {x : Row ι}

theorem control_iff : x ∈ Controlled R k ↔
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Device ι) (t : ℝ), 0 < t → t ≤ 1 →
      Fits R D (cost k t) → ‖action D.effect x‖ ≤ C*t := Iff.rfl

theorem sampled (hx : x ∈ R) : x ∈ Controlled R 0 := by
  refine ⟨1,one_pos,?_⟩
  intro D t _ _ h
  simpa [cost] using (h x hx)

theorem cost_step (k : ℕ) (t : ℝ) : cost (k+1) t = cost k (t^2) := by
  unfold cost
  rw [pow_succ,mul_comm (2^k),pow_mul]

theorem raise_le (h : k ≤ n) : Controlled R k ≤ Controlled R n := by
  intro x hx
  obtain ⟨C,hC,hx⟩ := control_iff.mp hx
  refine ⟨C,hC,?_⟩
  intro D t ht hu hf
  refine hx D t ht hu fun y hy => (hf y hy).trans ?_
  exact pow_le_pow_of_le_one ht.le hu (Nat.pow_le_pow_right (by decide) h)
#print axioms control_iff
#print axioms sampled
#print axioms cost_step
#print axioms raise_le

end Accuracy

end ADM.Slice
