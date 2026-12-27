import Formal.ClockBlindCostPlane

/-!
A term on the diagonal in the first label costs one port. Two entries with opposite changes of that label cost two, even for different dates.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindCost
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BlindFrame (oddPart plane localEntry rotated charge mid antisym)
open PortPoly (Lab Wins amplitude)
open LagMoment (Terms)
open PortRead (gain)
open scoped Matrix ComplexConjugate Real
variable {I : Type} [Fintype I] {i j k l n m a b : ℕ} {p q t u : ℝ}
variable {f g : ℝ → ℝ → ℝ} {F G : ℝ → ℝ → ℂ} {c z : ℂ} {x y : Lab}
variable {s w : Fin 3}

def entry (s : Fin 3) (x y : Lab) (p t : ℝ) := localEntry s p t x y

theorem diag (s : Fin 3) (i : Fin 2) :
    Form 1 (fun p t => rotated p (mid s t) i i) := by
  have u : Form 1 (fun p t => (oddPart p t:ℂ)) :=
    (Form.atom 1 (i:=1) (j:=0) (LagMoment.constant 1 0) (by omega)).agree
      (by intros;simp [basis])
  have k (p t : ℝ) : oddPart p (mid s t) = orient s * oddPart p t := by
    rw [oddPart,(trig s t).2,oddPart]
    ring
  fin_cases i
  · apply ((constant (1/2) 1).add (u.smul (-(orient s:ℂ)/2))).agree
    intro p _ t
    simp [BlindFrame.rotated,k]
    ring
  apply ((constant (1/2) 1).add (u.smul ((orient s:ℂ)/2))).agree
  intro p _ t
  simp [BlindFrame.rotated,k]
  ring

theorem single (s : Fin 3) (h : charge x = charge y) : Form 1 (entry s x y) := by
  by_cases g : x.1=x.2 ∧ y.1=y.2
  · have e : x.1 = y.1 := by
      unfold BlindFrame.charge at h
      generalize x.1 = i at *
      generalize y.1 = j at *
      fin_cases i <;> fin_cases j <;> simp_all
    apply (diag s y.1).agree
    intro p _ t
    rw [entry,localEntry,if_pos g,e]
  exact (constant 0 1).agree (by intros;rw [entry,localEntry,if_neg g])

theorem first_zero (h : charge y < charge x) : x.1=0 ∧ y.1=1 := by
  unfold BlindFrame.charge at h
  generalize x.1 = i at *
  generalize y.1 = j at *
  fin_cases i <;> fin_cases j <;> simp_all

theorem coupled {a b : Lab} (s w : Fin 3) (h : charge y < charge x) (k : charge a < charge b) :
    Form 2 (fun p t => entry s x y p t * entry w a b p t) := by
  by_cases g : x.1=x.2 ∧ y.1=y.2
  · by_cases r : a.1=a.2 ∧ b.1=b.2
    · obtain ⟨u,v⟩ := first_zero h
      obtain ⟨z,l⟩ := first_zero k
      apply ((product_form s w).smul (1/4)).agree
      intro p _ t
      simp only [entry,localEntry,if_pos g,if_pos r]
      rw [u,v,z,l]
      change _ = plane p (Real.cos (mid s t)) / 2 * (conj (plane p (Real.cos (mid w t))) / 2)
      ring
    exact (constant 0 2).agree (by intros;simp [entry,BlindFrame.localEntry,r])
  exact (constant 0 2).agree (by intros;simp [entry,BlindFrame.localEntry,g])

end ClockNetwork.BlindCost
