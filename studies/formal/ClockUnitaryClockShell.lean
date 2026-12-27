import Formal.ClockUnitaryClockModel
import Formal.ClockFrameShellLocal

/-!
Energy-r labels on the first system are paired with energy 2π−r on the second. The code uses one partner per basis label and tolerates degenerate levels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}
open ToneRead (spin)
variable {F : X → ℝ} {t s : ℝ}
open FrameShell (Iso Shell)
variable {Z : Type} [Fintype Z] {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}

def partner (C : Model U) (i : X) := 2 * Real.pi - C.F i
def total (C : Model U) (x : X × X) := C.F x.1 + partner C x.2
def localLaw (C : Model U) (x : X × X) := C.F x.1

def embed (C : Model U) : Matrix (X × X) X ℂ :=
  fun p j => if p.1=p.2 then C.Vᴴ p.1 j else 0

theorem bounds (C : Model U) (i : X) :
    (0 ≤ C.F i ∧ C.F i < 2*Real.pi) ∧ 0 < partner C i ∧ partner C i ≤ 2*Real.pi := by
  have w := C.bounded i
  unfold partner
  exact ⟨w,by linarith [w.2],by linarith [w.1]⟩

theorem shell (C : Model U) : Shell (embed C) (total C) (2*Real.pi) := by
  rintro ⟨i,j⟩ l h
  have e : i=j := by
    by_contra w
    exact h (by simp [embed,w])
  simp [total,partner,e]

theorem encoded (C : Model U) : Iso (embed C) := by
  have w : C.Vᴴᴴ * C.Vᴴ = 1 := CycleMaximum.dual C.valid
  rw [Iso,← w]
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.mul_apply]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single x]
  · simp [embed]
  · intro y _ p
    simp [embed,p.symm]
  simp

omit [Fintype X] in
theorem row (L : Y → ℝ) (t : ℝ) (E : Matrix Y X ℂ) (i : Y) (k : X) :
    (phases L t * E) i k = spin (L i * t) * E i k := by
  rw [phases,Matrix.diagonal_mul]

theorem relative (C : Model U) (t : ℝ) :
    phases (localLaw C) t * embed C = embed C * drive C t := by
  ext ⟨i,j⟩ k
  rw [row,Matrix.mul_apply]
  by_cases p : i=j
  · subst j
    have w := congrArg (fun M : Mat X => M i k) (transport C t)
    dsimp only at w
    rw [phases,Matrix.diagonal_mul,Matrix.mul_apply] at w
    simp only [embed,if_true,localLaw]
    exact w.symm
  simp [embed,p]

end ClockNetwork.UnitaryClock
