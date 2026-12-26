import Formal.ClockChallengeWeights

/-!
Aggregate repeated reference energies before counting. Moving from
labels to their energies preserves every bounded expectation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

variable (p : Law I)
def atom (p : Law I) (t x : ℝ) := p.mass {x} t

theorem atom_nn (t x : ℝ) : 0 ≤ atom p t x := by
  apply sum_nonneg
  intro i _
  split
  · exact p.nonneg i
  exact le_rfl

theorem contributes (i : I) : p.prob i ≤ atom p 0 (p.level i) := by
  let f := fun k => if p.takes {p.level i} 0 k then p.prob k else 0
  have a : ∀ j ∈ univ, 0 ≤ f j :=
    fun j _ => ite_nonneg (p.nonneg j) le_rfl
  have b : f i = p.prob i := by simp [f,Law.takes]
  exact b.symm.le.trans (single_le_sum a (mem_univ i))

theorem integrate (E : Finset ℝ) (F : ℝ → ℝ) (t : ℝ)
    (h : ∀ i, p.level i+t ∈ E) :
    ∑ x ∈ E, atom p t x * F x = ∑ i, p.prob i * F (p.level i+t) := by
  simp only [atom,Law.mass,Law.takes,Set.mem_singleton_iff,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [ite_mul,h i]

theorem inverse :
    ∑ i, p.prob i * (atom p 0 (p.level i))⁻¹ ≤ (p.footprint.card:ℝ) := by
  have a := integrate p p.footprint (fun x => (atom p 0 x)⁻¹) 0
    (by intro i;simp [Law.footprint])
  simp only [add_zero] at a
  rw [← a]
  calc
    _ ≤ ∑ _x ∈ p.footprint, (1:ℝ) := by
      apply sum_le_sum
      intro x _
      by_cases e : atom p 0 x = 0 <;> simp [e]
    _ = _ := by simp

end ClockNetwork.Challenge
