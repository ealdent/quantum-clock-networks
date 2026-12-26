import Formal.ClockTwinResidual

/-!
The first clock only chooses the phase to read on the second.
Any finite separable mixture with total mass one obeys an energy
width bound. The reference energy E is arbitrary.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Readout

def mass {X : Type} [Fintype X] (w : Twin X) := ∑ x, weight (w x)
def widthSq (E : ℝ) (w : Twin (Basis n q)) := mass (mismatch E w)

def dial (b : Bool) (x : Basis n q) := phase b (Wall.index x.1).1

def fringe (b : Bool) (e : (n:ZMod q) ≠ 0) (w : Twin (Basis n q)) :=
  ∑ x, response (modes b e) (w x) (dial b x)

def Separable {X I : Type} (w : I → Twin X) :=
  ∀ i, ∃ f u, w i = independent f u

variable (b : Bool) (e : (n:ZMod q) ≠ 0) (E : ℝ)

theorem one_product (t : ℝ) (f u : Wave n q) :
    t * (spacing n * fringe b e (independent f u)) ≤
    widthSq E (independent f u) + t^2*mass (independent f u) := by
  simp only [fringe,widthSq,mass,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  exact linear_bound (weight_nn _) (weight_nn _) (row_bound (modes b e)
    u (mismatch E (independent f u) x) (dial b x) (f x) (spacing n)
    (phase_unit ..) (spacing_identity E f u x b e)) t

variable {I : Type} [Fintype I] (w : I → Twin (Basis n q))

theorem separable_width (s : Separable w) (p : ∑ i, mass (w i) = 1) :
    (spacing n * ∑ i, fringe b e (w i))^2 ≤ 4 * ∑ i, widthSq E (w i) := by
  let t := spacing n * (∑ i, fringe b e (w i)) / 2
  have k (i) : t * (spacing n * fringe b e (w i)) ≤ widthSq E (w i)+t^2*mass (w i) := by
    obtain ⟨f,u,h⟩ := s i
    rw [h]; exact one_product b e E t f u
  have h := sum_le_sum (s:=univ) fun i _ => k i
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,p] at h
  unfold t at h
  linarith

theorem energy_test (p : ∑ i, mass (w i) = 1)
    (signal : 4 * ∑ i, widthSq E (w i) < (spacing n * ∑ i, fringe b e (w i))^2) :
    ¬ Separable w := fun s => (separable_width b e E w s p).not_gt signal

theorem zero_width (w : Twin (Basis n q)) (h : together w = (E:ℂ) • w) :
    widthSq E w = 0 := by
  simp [widthSq,mass,weight,mismatch,h]

end ClockNetwork.Resonance
