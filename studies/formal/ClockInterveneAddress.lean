import Formal.ClockInterveneFiniteOutside

/-! A stationary extension of any mixed clock state. The retained system holds the energy label coherently. Degenerate clock levels share one label. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Bridge
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
structure Encoding (H : A → ℝ) (E : M → ℝ) where
  atLevel : A → M
  fixed : ∀ i, H i + E (atLevel i) = 0
  same : ∀ i j, H i = H j → atLevel i = atLevel j

namespace Encoding
variable {H : A → ℝ} {E : M → ℝ} (c : Encoding H E)

def start (ρ : Table A) : Table (A × M) :=
  fun x y => if x.2 = c.atLevel x.1 ∧ y.2 = c.atLevel y.1 then ρ x.1 y.1 else 0

theorem state [Fintype A] [Fintype M] {ρ : Table A} (s : State ρ) :
    State (c.start ρ) := by
  constructor
  · simpa [total,Fintype.sum_prod_type,start] using s.one
  obtain ⟨P,b,f,g⟩ := s.gram
  refine ⟨P,b,fun x i => if x.2 = c.atLevel x.1 then f x.1 i else 0,?_⟩
  intro x y
  by_cases a : x.2 = c.atLevel x.1 <;> by_cases k : y.2 = c.atLevel y.1 <;>
    simp [start,a,k,g]

theorem stationary (ρ : Table A) : Invariant (sumLaw H E) (c.start ρ) := by
  intro x y z
  refine if_neg (fun w => z ?_)
  simp only [sumLaw,w.1,w.2,c.fixed]

/-- Unused combinations of two physical memories are retained in a
separate flag to make the emission an isometry everywhere. -/
def spare (v : M) := if v ∈ Set.range c.atLevel then none else some v

theorem spare_empty (a : A) : c.spare (c.atLevel a) = none := if_pos ⟨a,rfl⟩

theorem distinguish {x y : M} (e : E x = E y) (h : c.spare x = c.spare y) : x = y := by
  by_cases b : x ∈ Set.range c.atLevel <;> by_cases u : y ∈ Set.range c.atLevel
  · obtain ⟨a,rfl⟩ := b
    obtain ⟨z,rfl⟩ := u
    exact c.same a z (by linarith [c.fixed a,c.fixed z])
  all_goals simp [spare,b,u] at h
  exact h

variable (F : B → ℝ)

def stamp (x : M × B) := (E x.1 - F x.2,c.spare x.1)
abbrev Env := Set.range (c.stamp F)
def out (x : M) (y : B) : c.Env F := ⟨_,(x,y),rfl⟩

theorem distinct (b : B) (i j : M) : c.out F i b = c.out F j b ↔ i = j := by
  rw [Subtype.ext_iff]
  simp only [out,stamp,Prod.mk.injEq,sub_left_inj]
  exact ⟨fun a => c.distinguish a.1 a.2,fun h => by rw [h]; exact ⟨rfl,rfl⟩⟩

theorem surviving (i j : A) (b u : B) :
    c.out F (c.atLevel i) b = c.out F (c.atLevel j) u ↔ H i + F b = H j + F u := by
  rw [Subtype.ext_iff]
  simp only [out,stamp,spare_empty,Prod.mk.injEq,and_true]
  constructor <;> intro e <;> linarith [c.fixed i,c.fixed j]
end Encoding
end Bridge
end Decision

end ClockNetwork.Intervene.Visibility
