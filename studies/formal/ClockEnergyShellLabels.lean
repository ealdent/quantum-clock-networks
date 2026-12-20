import Formal.ClockEnergyShellSplit

/-!
Use local energy eigenbases, retaining a separate index for
each degenerate eigenvector. Additive total energy E means
equality of the two labels A(x) and E minus B(y).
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
variable {A : X → ℝ} {B : Y → ℝ} {E : ℝ}

def energy (A : X → ℝ) (B : Y → ℝ) (z : X × Y) := A z.1 + B z.2
def shell (A : X → ℝ) (B : Y → ℝ) (E : ℝ) (z : X × Y) := energy A B z = E
def delay (A : X → ℝ) (s : ℝ) (z : X × Y) := ToneRead.spin (A z.1*s)
def leakage (A : X → ℝ) (B : Y → ℝ) (E : ℝ) (ρ : Mat (X × Y)) :=
  outsideMass (shell A B E) ρ

abbrev Label (A : X → ℝ) (B : Y → ℝ) (E : ℝ) :=
  ↥(univ.image A ∪ univ.image (fun y => E-B y))
def lhs (A : X → ℝ) (B : Y → ℝ) (E : ℝ) (x : X) : Label A B E :=
  ⟨A x,mem_union_left _ (mem_image_of_mem _ (mem_univ x))⟩
def rhs (A : X → ℝ) (B : Y → ℝ) (E : ℝ) (y : Y) : Label A B E :=
  ⟨E-B y,mem_union_right _ (mem_image_of_mem (fun y => E-B y) (mem_univ y))⟩
def ticks (A : X → ℝ) (B : Y → ℝ) (E s : ℝ) (i : Label A B E) := ToneRead.spin (i.val*s)

theorem labels (A : X → ℝ) (B : Y → ℝ) (E : ℝ) :
    aligned (lhs A B E) (rhs A B E) = shell A B E := by
  funext z
  apply propext
  rw [aligned,Subtype.ext_iff]
  exact eq_sub_iff_add_eq

theorem phases (A : X → ℝ) (B : Y → ℝ) (E s : ℝ) :
    UnitPhases (ticks A B E s) := fun _ => ToneRead.unit _

theorem amount (A : X → ℝ) (B : Y → ℝ) (E : ℝ) (ρ : Mat (X × Y)) :
    leakage A B E ρ =
      ∑ z, if energy A B z = E then 0 else (ρ z z).re := by
  rw [leakage,outsideMass,answer,BinaryStates.probability,
    Subsingleton.elim (fun a b : X × Y => Classical.propDecidable (a=b))
      (inferInstance : DecidableEq (X × Y)),LinearMap.toMatrix'_one,
    Matrix.one_mul,Matrix.trace,Complex.re_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases e : energy A B z = E <;> simp [Matrix.diag_apply,rotate,part,shell,e]

end ClockNetwork.EnergyShell
