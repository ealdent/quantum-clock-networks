import Formal.ClockUniversalComponents

/-!
Guess the true sharp pair. All outcomes of the same
normalized measurement must conserve every listed law.
The success score includes every run.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable {I : Type} (d2 : 2 ≤ d) (L : Model d X Y) (α β : I → Source d)
variable (a : ∀ j, weight (α j) = 1) (b : ∀ j, weight (β j) = 1)
variable (r : Y → ℂ) (h : weight r = 1)
variable (M : Choice d → Operator (Space d X × Y))
def admissible := (∀ p, fixed L α β (M p)) ∧ ∑ p, M p = 1
def prob (p q : Choice d) := mean (M p) (product (sharpState L q) r)
def success := (∑ p, prob L r M p p) / (d:ℝ)^2
def optimum := ((components α).card:ℝ)*(components β).card / (d:ℝ)^2

variable (m : admissible L α β M)
include m in
theorem positive (p q : Choice d) : 0 ≤ prob L r M p q :=
  (m.1 p).1.lower _

include m h in
theorem certain (q : Choice d) : ∑ p, prob L r M p q = 1 := by
  let u := product (sharpState L q) r
  have g : ∑ p, dot u (M p u) = dot u ((∑ p, M p) u) := by
    rw [LinearMap.sum_apply,dot]
    simp only [dot,sum_apply,mul_sum]
    exact sum_comm
  simp only [prob,mean,← Complex.re_sum]
  rw [g,m.2,Module.End.one_apply,dot_self,Complex.ofReal_re]
  rw [mass_product,sharp_weight,h,mul_one]

include m d2 a b in
theorem by_group (p q : Choice d) :
    prob L r M p (report α β q) = prob L r M p q := by
  let Q := response L (M p)
  have w := (exact_tests d2 L α β a b Q).mp ⟨M p,m.1 p,rfl⟩
  have f : Q (report α β q) = Q q := by
    rcases q with ⟨x,y⟩
    exact (grouping α (fun z => Q (z,rep β y))
      (fun j u v g t => (w.2 j).1 u v g t _) x).trans
      (grouping β (fun z => Q (x,z)) (fun j u v g t => (w.2 j).2 u v g t _) y)
  rw [prob,prob,history_mean d2 L _ (m.1 p).2.1,history_mean d2 L _ (m.1 p).2.1]
  exact congrArg (fun S => mean S r) f

end ClockNetwork.Universal
