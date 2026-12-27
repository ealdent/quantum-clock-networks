import Formal.ClockQuadratureCross

/-!
With a multiply degenerate pair of complementary local
energies, a two-corner Bell state has fixed energy and is
entangled, but the shift acts by one global phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Quadrature
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness ClockTrials
open scoped ComplexConjugate
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {A : X → ℝ} {B : Y → ℝ} {ρ : Mat (X × Y)}
variable {i j : X × Y} {s t g a b ε : ℝ} {z : ℂ} {f : Bool}
open Real
variable {w : Fin 5 → ℝ} {x y : ℝ}
variable {E : ℝ} {K : Type} [Fintype K]

def bell (i j : X × Y) := ray (probe i j 1)

omit [Fintype X] [Fintype Y] in
theorem corners (i j x y : X × Y) (l : bell i j x y ≠ 0) :
    (x=i ∨ x=j) ∧ (y=i ∨ y=j) := by
  change probe i j 1 x * conj (probe i j 1 y) ≠ 0 at l
  constructor
  · by_contra! a
    simp [probe,superpose,Meter.ket,Ne.symm a.1,Ne.symm a.2] at l
  by_contra! a
  simp [probe,superpose,Meter.ket,Ne.symm a.1,Ne.symm a.2] at l

theorem entangled (a : i.1 ≠ j.1) (b : i.2 ≠ j.2) : ¬EnergyShell.Separable (bell i j) := by
  intro h
  have u := cross h i j
  have d : i ≠ j := fun e => a (by rw [e])
  have r : bell i j (swapAt i j) (swapAt i j) = 0 := by
    rcases i with ⟨x,y⟩
    rcases j with ⟨x',y'⟩
    simp only at a b
    simp [bell,ray,Matrix.vecMulVec_apply,probe,superpose,Meter.ket,swapAt,b,Ne.symm a]
  have s : bell i j (swapAt j i) (swapAt j i) = 0 := by
    rcases i with ⟨x,y⟩
    rcases j with ⟨x',y'⟩
    simp only at a b
    simp [bell,ray,Matrix.vecMulVec_apply,probe,superpose,Meter.ket,swapAt,a,Ne.symm b]
  rw [r,s,Complex.zero_re,zero_add] at u
  have p : bell i j i j ≠ 0 := by
    simp [bell,ray,Matrix.vecMulVec_apply,probe,superpose,Meter.ket,d,Ne.symm d]
  exact (mul_pos two_pos (norm_pos_iff.mpr p)).not_ge u

theorem silent (l : ¬Thin A B E) :
    ∃ σ, State σ ∧ Confined A B E σ ∧ ¬EnergyShell.Separable σ ∧ ¬Active A σ := by
  unfold Thin at l
  push Not at l
  obtain ⟨i,j,e,g,p,a,b⟩ := l
  have d : i ≠ j := fun r => a (by rw [r])
  refine ⟨bell i j,⟨ray_psd _,?_⟩,?_,entangled a b,?_⟩
  · rw [bell,trace_ray,← dot_self,balanced d norm_one]
  · intro x y h
    rcases corners i j x y h with ⟨rfl|rfl,rfl|rfl⟩ <;> exact ⟨by assumption,by assumption⟩
  rintro ⟨x,y,h,n⟩
  rcases corners i j x y h with ⟨rfl|rfl,rfl|rfl⟩ <;> exact n (by first | rfl | exact p | exact p.symm)

end ClockNetwork.Quadrature
