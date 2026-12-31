import TorusCanonicalAutonomousPath
/-! # Reversible propagation over internal register bits -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)]
    {m : Program A κ} {V : Pathway A} {idx : ℕ → ι}
variable {d : ℕ}

abbrev Face (d : ℕ) := Finset (Fin d)
abbrev vertex (A : ι → Type) (idx : ℕ → ι) (d : ℕ) (S : Face d) := A (idx S.card)
abbrev Cube (A : ι → Type) (idx : ℕ → ι) (d : ℕ) := Book (vertex A idx d)

theorem card_inc (S : Face d) (i : Fin d) : (insert i S).card = (S.erase i).card + 1 := by
  by_cases hi : i ∈ S
  · rw [Finset.insert_eq_of_mem hi,Finset.card_erase_add_one hi]
  · rw [Finset.card_insert_of_notMem hi,Finset.erase_eq_of_notMem hi]

omit [Fintype ι] in
theorem Route.adjacent (h : Route m idx) (S : Face d) (i : Fin d) :
    Adjacent m (idx (S.erase i).card) (idx (insert i S).card) := by
  rw [card_inc]
  exact h.2 _

/-- Doubling the edge labels keeps the index set a product. Each physical
edge occurs twice, so the running Hamiltonian is half the constraint. -/
def cube (h : Route m idx) (d : ℕ) : Program (vertex A idx d) (Face d × Fin d) where
  root := ∅
  link e := ⟨e.1.erase e.2, insert e.2 e.1, (h.adjacent e.1 e.2).choose⟩
  reach := by
    intro p h₀ hs S
    induction S using Finset.induction_on with
    | empty => exact h₀
    | @insert i T hi ih =>
      have hh := hs (T,i)
      change p (T.erase i) → p (insert i T) at hh
      exact hh (by rw [Finset.erase_eq_of_notMem hi]; exact ih)

def stages (V : Pathway A) (idx : ℕ → ι) (d : ℕ) : Pathway (vertex A idx d) :=
  fun S => V (idx S.card)

omit [Fintype ι] in
theorem Solves.cube (hv : Solves m V) (h : Route m idx) (d : ℕ) :
    Solves (cube h d) (stages V idx d) where
  onto := by
    change Function.Surjective (V (idx 0))
    rw [h.1]
    exact hv.onto
  next e x := (h.adjacent e.1 e.2).local_gate.implements hv x

omit [Fintype ι] in
theorem cube_kernel (hv : Solves m V) (h : Route m idx) (z : Cube A idx d) :
    constraint (cube h d) z = 0 ↔ ∃ x, encode (cube h d) (stages V idx d) x = z :=
  (hv.cube h d).kernel z

#print axioms card_inc
#print axioms Route.adjacent
#print axioms Solves.cube
#print axioms cube_kernel

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
