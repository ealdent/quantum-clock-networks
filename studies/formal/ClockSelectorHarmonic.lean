import Formal.ClockSelectorPoincare

/-!
Combine the first harmonic with its reflection. Each has
zero sum and attains the optimal cyclic constant. The same is
true of their sum by the parallelogram identity.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {m : ℕ}

variable {n : ℕ} [NeZero n] [Fact (2 < n)]
open Circle

theorem parallelogram {X : Type} [Fintype X] (u v : X → ℂ) :
    weight (u+v)+weight (u-v) = 2*weight u + 2*weight v := by
  simp only [weight,Pi.add_apply,Pi.sub_apply,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Complex.normSq_add,Complex.normSq_sub]; ring

theorem exact_sum (u v : ZMod n → ℂ) (s : ∑ i, u i = 0) (t : ∑ i, v i = 0)
    (a : weight (grad u) = baseRate n * weight u)
    (b : weight (grad v) = baseRate n * weight v) :
    weight (grad (u+v)) = baseRate n * weight (u+v) := by
  have p := cycle_bound (u-v) (by simp [sum_sub_distrib,s,t])
  have q := cycle_bound (u+v) (by simp [sum_add_distrib,s,t])
  have w := parallelogram (grad u) (grad v)
  have c : grad u + grad v = grad (u+v) := by
    funext i; simp only [Pi.add_apply,grad]; ring
  have d : grad u - grad v = grad (u-v) := by
    funext i; simp only [Pi.sub_apply,grad]; ring
  rw [c,d,a,b] at w
  exact le_antisymm (by linarith only [w,p,congrArg (baseRate n * ·) (parallelogram u v)]) q

def opposite (z : ZMod n) := (-1:ZMod n) - z
def note (z : ZMod n) := ZMod.stdAddChar z
def cosine (z : ZMod n) := note z + note (opposite z)

omit [Fact (2 < n)] in
theorem cosine_equal (z : ZMod n) : cosine (opposite z) = cosine z := by
  rw [cosine,cosine,show opposite (opposite z) = z from sub_sub_cancel ..,add_comm]

theorem note_sum : ∑ i : ZMod n, note i = 0 := first_sum

theorem backward_sum : ∑ i : ZMod n, note (opposite i) = 0 :=
  (Equiv.sum_comp (Equiv.subLeft (-1:ZMod n)) note).trans note_sum

theorem cosine_sum : ∑ i : ZMod n, cosine i = 0 := by
  simp only [cosine,sum_add_distrib,note_sum,backward_sum,zero_add]

theorem note_exact :
    weight (grad (note (n:=n))) = baseRate n * weight (note (n:=n)) := by
  rw [show weight (grad (note (n:=n))) = _ from first_weight (n:=n)]
  simp [weight,note,harmonic_unit,ZMod.card,mul_comm]

theorem backward_exact :
    weight (grad (fun z : ZMod n => note (opposite z))) =
      baseRate n * weight (fun z : ZMod n => note (opposite z)) := by
  have u : weight (fun z : ZMod n => note (opposite z)) = weight (note (n:=n)) :=
    Equiv.sum_comp (Equiv.subLeft (-1:ZMod n)) (fun z => Complex.normSq (note z))
  have v (i : ZMod n) : grad (fun z => note (opposite z)) i =
      note (opposite i) - note (opposite i+1) := by
    rw [grad,show opposite (i-1) = opposite i+1 by unfold opposite;ring]
  rw [u,← note_exact,← backwards (note (n:=n)),weight]
  simp only [v]
  exact Equiv.sum_comp (Equiv.subLeft (-1:ZMod n))
    (fun z => Complex.normSq (note z - note (z+1)))

theorem cosine_exact :
    weight (grad (cosine (n:=n))) = baseRate n * weight (cosine (n:=n)) :=
  exact_sum _ _ note_sum backward_sum note_exact backward_exact

end ClockNetwork.Selection
