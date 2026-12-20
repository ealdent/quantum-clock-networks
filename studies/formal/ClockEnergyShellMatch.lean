import Formal.ClockEnergyShellSum

/-!
Group the local eigenbases by arbitrary finite labels.
A sector of fixed additive energy corresponds to equality
of a left label with the complementary right label.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EnergyShell
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexConjugate
variable {X Y K Z I : Type} [Fintype X] [Fintype Y] [Fintype K] [Fintype Z] [Fintype I]
variable {T : Operator Z} {u v : Z → ℂ} {φ ψ : K → ℂ}
variable {L : X → K} {R : Y → K} {a : X → ℂ} {b : Y → ℂ}
variable {M : Operator (X × Y)} {ρ : Mat (X × Y)}

def sector (L : X → K) (i : K) (a : X → ℂ) (x : X) :=
  if L x = i then a x else 0

def block (L : X → K) (R : Y → K) (a : X → ℂ) (b : Y → ℂ) (i : K) :=
  Apparatus.product (sector L i a) (sector R i b)

def aligned (L : X → K) (R : Y → K) (z : X × Y) := L z.1 = R z.2
def part (D : Z → Prop) (v : Z → ℂ) (z : Z) := if D z then v z else 0
def change (L : X → K) (φ : K → ℂ) (v : X × Y → ℂ) (z : X × Y) := φ (L z.1)*v z

omit [Fintype K] in
theorem orthogonal (L : X → K) (a : X → ℂ) (i j : K) (k : i ≠ j) :
    dot (sector L i a) (sector L j a) = 0 := by
  apply sum_eq_zero
  intro x _
  by_cases e : L x = i <;> simp [sector,e,k]

theorem total (L : X → K) (a : X → ℂ) : ∑ i, weight (sector L i a) = weight a := by
  unfold weight
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp [sector,apply_ite Complex.normSq]

omit [Fintype X] [Fintype Y] in
theorem same (L : X → K) (R : Y → K) (a : X → ℂ) (b : Y → ℂ) (φ : K → ℂ) :
    part (aligned L R) (change L φ (Apparatus.product a b)) =
      phased (block L R a b) φ := by
  funext z
  rw [phased,Finset.sum_apply,sum_eq_single_of_mem (L z.1) (mem_univ _)]
  · by_cases h : L z.1 = R z.2
    · simp [part,aligned,change,block,sector,Apparatus.product,h]
    simp [part,aligned,block,sector,Apparatus.product,h,Ne.symm h]
  intro j _ g
  simp [block,sector,Apparatus.product,Ne.symm g]

theorem mass (L : X → K) (R : Y → K) (a : X → ℂ) (b : Y → ℂ) :
    weight (part (aligned L R) (Apparatus.product a b)) =
      ∑ i, weight (sector L i a) * weight (sector R i b) := by
  unfold weight
  rw [Fintype.sum_prod_type]
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (L x) (mem_univ _)]
  · rw [mul_sum]
    exact sum_congr rfl fun y _ => by
      by_cases e : L x = R y
      · simp [part,aligned,sector,Apparatus.product,e]
      simp [part,aligned,sector,e,Ne.symm e]
  intro k _ g
  simp [sector,Ne.symm g]

end ClockNetwork.EnergyShell
