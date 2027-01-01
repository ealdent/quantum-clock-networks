import TorusCanonicalAutonomousBorn
/-! # Local identity instructions enlarge the readable part of the history -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} {A : ι → Type} [Fintype ι] [∀ i, Fintype (A i)]
open ContinuousLinearMap (adjoint)

def enlarged {ι : Type} (A : ι → Type) (i : ι) (N : ℕ) : ι ⊕ Fin (N+1) → Type
  | .inl j => A j
  | .inr _ => A i

instance finite_enlarged (i : ι) (N : ℕ) : ∀ b, Fintype (enlarged A i N b)
  | .inl j => inferInstanceAs (Fintype (A j))
  | .inr _ => inferInstanceAs (Fintype (A i))

def prolong (m : Program A κ) (i : ι) (N : ℕ) :
    κ ⊕ Fin (N+1) → Link (enlarged A i N)
  | .inl e => ⟨.inl (m.link e).src,.inl (m.link e).dst,(m.link e).gate⟩
  | .inr j => Fin.cases
    ⟨.inl i,.inr 0,LinearIsometry.id⟩
    (fun b : Fin N => ⟨.inr b.castSucc,.inr b.succ,LinearIsometry.id⟩) j

/-- Add N+1 further idle positions, using only nearest neighbors. -/
def pad (m : Program A κ) (i : ι) (N : ℕ) :
    Program (enlarged A i N) (κ ⊕ Fin (N+1)) where
  root := .inl m.root
  link := prolong m i N
  reach := by
    intro p h₀ hs
    have h₁ : ∀ j, p (.inl j) := m.reach (fun j => p (.inl j)) h₀ (fun e => hs (.inl e))
    have h₂ : ∀ b, p (.inr b) :=
      Fin.induction (hs (.inr 0) (h₁ i)) (fun j => hs (.inr j.succ))
    rintro (j|b)
    · exact h₁ j
    · exact h₂ b

def longer (V : Pathway A) (i : ι) (N : ℕ) : Pathway (enlarged A i N)
  | .inl j => V j
  | .inr _ => V i

omit [Fintype ι] in
theorem Solves.pad {m : Program A κ} {V : Pathway A} (H : Solves m V) (i : ι) (N : ℕ) :
    Solves (Autonomous.pad m i N) (longer V i N) where
  onto := H.onto
  next := by
    rintro (e|j) x
    · exact H.next e x
    cases j using Fin.cases <;> rfl

variable [Fintype κ]

theorem idle_zero {m : Program A κ} {V : Pathway A} (H : Solves m V) (i : ι) (N : ℕ)
    (x : System) :
    constraint (pad m i N) (encode (pad m i N) (longer V i N) x) = 0 :=
  (H.pad i N).ground x

omit [Fintype κ] in
theorem idle_at (m : Program A κ) (V : Pathway A) (i : ι) (N : ℕ)
    (x : System) (j : Fin (N+1)) (o : A i) :
    encode (pad m i N) (longer V i N) x (.inr j) o =
      factor (ι ⊕ Fin (N+1)) • V i x o := rfl

#print axioms prolong
#print axioms pad
#print axioms Solves.pad
#print axioms idle_zero
#print axioms idle_at

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
