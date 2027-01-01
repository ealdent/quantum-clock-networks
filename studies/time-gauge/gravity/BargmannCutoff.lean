import BargmannHermitian

/-! # Finite occupation cutoffs and physical charge blocks -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cutoff (ι : Type) [Fintype ι] [DecidableEq ι] : ℕ → Finset (Multiset ι)
  | 0 => {0}
  | n+1 => insert 0 ((Finset.univ ×ˢ cutoff ι n).image fun p => p.1 ::ₘ p.2)

@[simp] theorem mem_cutoff (μ : Multiset ι) (n : ℕ) : μ ∈ cutoff ι n ↔ μ.card ≤ n := by
  induction n generalizing μ with
  | zero => simp [cutoff]
  | succ n ih =>
    rw [cutoff,Finset.mem_insert,Finset.mem_image]
    constructor
    · rintro (rfl|⟨⟨i,v⟩,h,rfl⟩)
      · simp
      rw [Multiset.card_cons]
      exact Nat.succ_le_succ ((ih v).mp (Finset.mem_product.mp h).2)
    · cases μ using Multiset.induction_on with
      | empty => exact fun _ => Or.inl rfl
      | cons i v _ =>
        rw [Multiset.card_cons,Nat.succ_le_succ_iff]
        exact fun h => Or.inr ⟨(i,v),Finset.mem_product.mpr
          ⟨Finset.mem_univ _,(ih v).mpr h⟩,rfl⟩

theorem cutoff_mono {m n : ℕ} (h : m ≤ n) : cutoff ι m ⊆ cutoff ι n := by
  intro μ hu
  exact (mem_cutoff μ n).mpr (((mem_cutoff μ m).mp hu).trans h)

#print axioms mem_cutoff
#print axioms cutoff_mono

end ADM.Quantum.Bargmann
