import Formal.ClockWalkProbeEncoding
import Formal.ClockWalkProbeDistinguish

/-!
For any finite set of event labels choose a single qubit probe. It is fixed independently of graph size and walk length. Its final ray identifies a reduced route in the exact-state sense.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkProbe
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open scoped Matrix ComplexConjugate
variable {x y : ℂ} {a b : ZMod 5} {i j : Fin 4} {l : List (Fin 4)}
variable {E : Type} {M : E → Mat Bit} {u v : List E} {n : ℕ}
variable {r s : List Letter} {k : ℕ}
variable {a₀ b₀ : E} {w : List E}

theorem coded (q : Names E k) : Probe q.gateFor (2*k+1) := by
  refine ⟨fun _ => change_basis _,fun _ => twice _,?_⟩
  rintro (_|⟨a,w⟩) h b
  · exact (b rfl).elim
  obtain ⟨l,r,j,v⟩ := expand q h
  have g := signal _ (after (q.avoid _) (q.admissible a) r) (by simp)
  rw [one_mul] at g
  rw [v]
  exact g.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) j) (Complex.normSq_nonneg _))

theorem available [Fintype E] (b : Fintype.card E ≤ 2^k) :
    ∃ M : E → Mat Bit, (∀ i, (M i)ᴴ = M i) ∧ Probe M (2*k+1) := by
  obtain ⟨q⟩ := assign b
  exact ⟨_,fun i => fixed (q.name i),coded q⟩

theorem universal (E : Type) [Fintype E] :
    ∃ M : E → Mat Bit, (∀ i, BasisChange (M i) ∧ (M i)ᴴ = M i ∧ M i * M i = 1) ∧
      ∀ u v : List E, Reduced u → Reduced v →
        (ray (act M u home) = ray (act M v home) ↔ u = v) := by
  obtain ⟨M,u,h⟩ := available (E:=E) (k:=Fintype.card E) Nat.lt_two_pow_self.le
  exact ⟨M,fun i => ⟨h.unitary i,u i,h.involutive i⟩,fun _ _ a b => rays h a b⟩

theorem quantitative [Fintype E] (b : Fintype.card E ≤ 2^k) :
    ∃ M : E → Mat Bit, (∀ i, BasisChange (M i) ∧ (M i)ᴴ = M i) ∧
      ∀ u v : List E, Reduced u → Reduced v → u ≠ v →
        1/(5:ℝ)^((2*k+1)*(u.length+v.length)) ≤
          1 - Complex.normSq (dot (act M u home) (act M v home)) := by
  obtain ⟨M,u,h⟩ := available b
  exact ⟨M,fun i => ⟨h.unitary i,u i⟩,fun _ _ => separation h⟩

end ClockNetwork.WalkProbe
