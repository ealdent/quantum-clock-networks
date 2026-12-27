import Formal.ClockOffsetPenalties

/-!
The zero-cost statement is a ground-state theorem for a
specific finite Hermitian operator on all eight flag sectors.
Local source replacement changes just one summand.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (φ ψ : Source d) (u : Space d X → ℂ)

def sourceTerm (i : Bool) (f : Source d) : Operator (Space d X) := gram (localTests i (pin f))
def law := gram (tests A B) + sourceTerm (X:=X) true φ + sourceTerm false ψ

theorem symmetric : SymmetricOp (law A B φ ψ) := by
  intro v w
  simp only [law,sourceTerm,LinearMap.add_apply,Selection.dot_add_r,form]
  rw [← dual w (gram (tests A B) v + gram (localTests true (pin φ)) v +
    gram (localTests false (pin ψ)) v)]
  simp only [Selection.dot_add_r,form,map_add,dual]

theorem implements : dot u (law A B φ ψ u) = (energy A B φ ψ u:ℂ) := by
  simp only [law,sourceTerm,LinearMap.add_apply,Selection.dot_add_r,form,dot_self,
    common_cost,private_cost,energy,Complex.ofReal_add]

theorem positive : 0 ≤ (dot u (law A B φ ψ u)).re := by
  rw [implements,Complex.ofReal_re]
  exact minimum ..

theorem vanishes :
    Eigen (law A B φ ψ) 0 u ↔ energy A B φ ψ u = 0 := by
  rw [Eigen,Complex.ofReal_zero,zero_smul]
  constructor
  · intro h
    have e := implements A B φ ψ u
    rw [h] at e
    simpa [dot] using e.symm
  rw [zero_iff,← common_iff,← common_cost,← private_cost,← private_cost,← gram_zero,
    ← gram_zero,← gram_zero]
  rintro ⟨a,b,c⟩
  simp only [law,sourceTerm,LinearMap.add_apply,a,b,c,add_zero]

theorem selection (h : weight φ = 1) (k : weight ψ = 1) :
    SymmetricOp (law A B φ ψ) ∧ (∀ v, 0 ≤ (dot v (law A B φ ψ v)).re) ∧
    weight (prepare A B φ ψ) = 1 ∧ Eigen (law A B φ ψ) 0 (prepare A B φ ψ) ∧
    ∀ v, Eigen (law A B φ ψ) 0 v ↔ ∃ c : ℂ, v = c • prepare A B φ ψ := by
  obtain ⟨a,b⟩ := ground A B φ ψ h k
  exact ⟨symmetric A B φ ψ,positive A B φ ψ,a,(vanishes ..).mpr b,
    fun v => (vanishes ..).trans (unique_ray A B φ ψ v h k)⟩

end ClockNetwork.Offset
