import Formal.ClockDateRiskUpper

/-!
Take the infimum over any class of complete measurements containing the indicated square-root reader. The estimate then covers the unrestricted and the energy-conserving optima at once.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateRisk
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader
variable {f g : ℝ → ℝ} {x y η : ℝ} {R K : Mat Z}

def allowed (U : I → Mat Z) (M : I → Operator Z) :=
  ∀ H, (∀ i, Commute H (U i)) → ∀ i, Commute H (mat (M i))

def scores (U : I → Mat Z) (L : (I → Operator Z) → Prop) :=
  {x : ℝ | ∃ M, Reservoir.POVM M ∧ L M ∧ DateReader.errors M U = x}

def best (U : I → Mat Z) (L : (I → Operator Z) → Prop) := sInf (scores U L)

theorem bounds (x : ℝ) : 0 < denom x := by
  unfold denom
  positivity

theorem bounded (q : ∀ i, State (U i)) (L : (I → Operator Z) → Prop) :
    BddBelow (scores U L) := by
  refine ⟨0,?_⟩
  rintro _ ⟨M,h,_,rfl⟩
  exact sum_nonneg fun i _ => DateReader.nonnegative h (q i)

theorem interval (p : 0 < c) (q : ∀ i, State (U i)) (v : ∀ i, Flat c (U i))
    (g : 0 ≤ η) (e : c^2 * TickLimit.cross U ≤ η^2) (o : I)
    {L : (I → Operator Z) → Prop} (b : L (reader c U o)) :
    value c U / denom η ≤ best U L ∧
    best U L ≤ DateReader.errors (reader c U o) U ∧
    DateReader.errors (reader c U o) U ≤ value c U / denom (-η) := by
  obtain ⟨h,_,w⟩ := achieve p q v g e o
  have t : DateReader.errors (reader c U o) U ∈ scores U L := ⟨_,h,b,rfl⟩
  refine ⟨le_csInf ⟨_,t⟩ ?_,csInf_le (bounded q L) t,?_⟩
  · rintro _ ⟨M,d,_,rfl⟩
    rw [div_le_iff₀ (bounds η),mul_comm]
    exact converse p q v g e d
  rw [le_div_iff₀ (bounds _),mul_comm]
  exact w

theorem conserving (p : 0 < c) (q : ∀ i, State (U i)) (v : ∀ i, Flat c (U i))
    (g : 0 ≤ η) (e : c^2 * TickLimit.cross U ≤ η^2) (o : I) :
    value c U / denom η ≤ best U (allowed U) ∧
    best U (allowed U) ≤ value c U / denom (-η) := by
  obtain ⟨a,b,d⟩ := interval p q v g e o (L:=allowed U) (achieve p q v g e o).2.1
  exact ⟨a,b.trans d⟩

end ClockNetwork.DateRisk
