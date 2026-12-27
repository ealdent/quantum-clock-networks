import Formal.ClockToleranceElement

/-!
Read the real part of the output at the correct input
and every input with two differences. These positions
are disjoint from the trial vector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y))
variable (t : Sharp L T) (e : Apparatus.Effect T)
variable (r : Y → ℂ) (h : weight r = 1) (p : Choice d)
def atEven (f : Choice d → ℝ) (p q : Choice d) := sides p (amount L f q)
include d2 t e in
theorem even_entry (q : Choice d) (g : ¬ adjacent p q) :
    (component L T r p q).re = atEven L (outcome L T r) p q := by
  rw [action,atEven,sides,sides,sideA,sideA,sideB,sideB,Complex.add_re,
    Complex.re_sum,Complex.re_sum]
  refine congrArg₂ (·+·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun j hj => ?_)
  · have a : q ≠ (i,p.2) := by
      rintro rfl
      exact g (Or.inl ⟨in_rest.mp hi,rfl⟩)
    rw [element d2 L T t e r _ _ a,Complex.ofReal_re]
  have a : q ≠ (p.1,j) := by
    rintro rfl
    exact g (Or.inr ⟨rfl,in_rest.mp hj⟩)
  rw [element d2 L T t e r _ _ a,Complex.ofReal_re]

variable (f : Choice d → ℝ)
theorem at_hit :
    atEven L f p p = gain L * (sides p f - 2*n d*f p) := by
  have g : atEven L f p p = sides p (fun t => gain L*(f t-f p)) := by
    exact congrArg₂ (·+·)
      (sum_congr rfl fun i hi => if_pos (Or.inl ⟨in_rest.mp hi,rfl⟩))
      (sum_congr rfl fun j hj => if_pos (Or.inr ⟨rfl,in_rest.mp hj⟩))
  simp only [g,sides,sideA,sideB,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,size_rest]
  ring

end ClockNetwork.Tolerance
