import Formal.ClockMixedReferenceMinimum

/-!
A classical draw independent of the preparation. Both the reference
space and the reference state may change from branch to branch.
There is a pure lottery with identical statistics and mean dimension
equal to the original mean number of occupied energies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.MixedReference
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {H P : Operator X} {K : Operator Y} {E : I → ℝ}

structure Lottery (H : Operator X) (I : Type) [Fintype I] where
  chance : I → ℝ
  nonneg : ∀ i, 0 ≤ chance i
  total : ∑ i, chance i = 1
  space : I → Type
  finite : ∀ i, Fintype (space i)
  device : ∀ i, @Device X _ H (space i) (finite i)

namespace Lottery
variable (L : Lottery H I)
def cost : ℝ := ∑ i, L.chance i * (@Fintype.card (L.space i) (L.finite i) : ℝ)
def size (i : I) : ℕ :=
  letI := L.finite i
  count (L.device i)
def occupied : ℝ := ∑ i, L.chance i * L.size i
def branch (ρ : Mat X) (i : I) :=
  letI := L.finite i
  (L.device i).yes ρ
def reply (ρ : Mat X) := ∑ i, L.chance i * L.branch ρ i

theorem occupied_le : L.occupied ≤ L.cost := by
  apply sum_le_sum
  intro i _
  letI := L.finite i
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (count_le (L.device i))) (L.nonneg _)

theorem reduce (s : SymmetricOp H) :
    ∃ A : Challenge.Plan H I, A.capacity = L.occupied ∧
      ∀ ρ : Mat X, ρ.PosSemidef → L.reply ρ = BinaryStates.reply A ρ := by
  have g (i : I) :=
    letI := L.finite i
    compress (L.device i) s
  choose Z f A k h using g
  let B : Challenge.Plan H I := ⟨L.chance,L.nonneg,L.total,Z,f,A⟩
  refine ⟨B,?_,?_⟩
  · apply sum_congr rfl
    intro i _
    exact congrArg (fun n : ℕ => L.chance i * (n:ℝ)) (k i)
  intro ρ v
  apply sum_congr rfl
  intro i _
  exact congrArg (L.chance i * ·) (h i ρ v)

end Lottery

def allow (A : Challenge.Plan H I) : Lottery H I where
  chance := A.chance
  nonneg := A.nonneg
  total := A.total
  space := A.space
  finite := A.finite
  device i :=
    letI := A.finite i
    lift (A.reader i)

theorem allow_cost (A : Challenge.Plan H I) : (allow A).cost = A.capacity := rfl

theorem allow_reply (A : Challenge.Plan H I) {ρ : Mat X} (p : ρ.PosSemidef) :
    (allow A).reply ρ = BinaryStates.reply A ρ := by
  apply sum_congr rfl
  intro i _
  letI := A.finite i
  exact congrArg (A.chance i * ·) (lift_yes (A.reader i) p)

end ClockNetwork.MixedReference
