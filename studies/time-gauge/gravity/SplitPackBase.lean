import SplitCost

/-! # Isolated indices of a tuple of lattice centers -/
noncomputable section
namespace ADM.Split.Pack
open SplitLimit Cost Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {k n : ℕ}

/-- Isolation refers to indices. Two equal entries at different indices are neighbors. -/
def isolates (x : Fin k → Site n) : Finset (Fin k) :=
  univ.filter (fun i => ∀ l, l ≠ i → x l ∉ overlaps (x i))

theorem mem_isolates {x : Fin k → Site n} {i : Fin k} :
    i ∈ isolates x ↔ ∀ l, l ≠ i → x l ∉ overlaps (x i) := by
  simp only [isolates,mem_filter,mem_univ,true_and]

theorem card_isolates_le (x : Fin k → Site n) : (isolates x).card ≤ k := by
  simpa using card_le_univ (isolates x)

#print axioms mem_isolates
#print axioms card_isolates_le
end ADM.Split.Pack
