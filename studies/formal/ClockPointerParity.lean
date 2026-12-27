import Formal.ClockDial
import Formal.ClockPointerHermitian

/-!
Energy of biasing a fair setting at fixed Hamiltonian.
Exchange the choice without disturbing the record. The part odd
under that exchange pays its entire mass to the original field.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

open scoped ComplexConjugate
def opposite (i : Label) : Label := (!i.1,i.2)
theorem twice_opposite : Function.Involutive opposite := by
  rintro ⟨i,a⟩
  simp [opposite]
def mirror (w : Joint X) : Joint X := fun i => w (opposite i)

variable (w : Joint X) (r : Ket Bool)
theorem same_field (i : Label) :
    (initial fair r).amp (opposite i) = (initial fair r).amp i := by
  cases i; simp [opposite,calibrated,fair_amp]

theorem mirrored : field (initial fair r) (mirror w) = field (initial fair r) w := by
  have t (f : Label → ℝ) : ∑ i, f (opposite i) = ∑ i, f i :=
    Equiv.sum_comp twice_opposite.toPerm f
  have p (i k j) : diff (initial fair r) (mirror w) i k j =
      diff (initial fair r) w (opposite i) (opposite k) j := by
    rw [diff,diff,same_field,same_field]; rfl
  unfold field
  simp only [p]
  conv_rhs => rw [← t]
  congr 1
  exact sum_congr rfl fun i _ => t (fun k => ∑ j, weight (diff (initial fair r) w (opposite i) k j))

theorem odd (z : Joint X) (p : ∀ i j x, z (opposite i) j x = -z i j x) :
    field (initial fair r) z = total z := by
  have d : pin z (initial fair r) = z := by
    funext i j x
    have k : ∑ t, conj ((initial fair r).amp t) * ((initial fair r).amp i * z t j x) = 0 := by
      let f := fun t => conj ((initial fair r).amp t) * ((initial fair r).amp i * z t j x)
      have h : ∑ t, f (opposite t) = ∑ t, f t := Equiv.sum_comp twice_opposite.toPerm f
      simp only [f,p,same_field,mul_neg,sum_neg_distrib] at h
      linear_combination -h / 2
    simp only [pin,diff,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib,k,sub_zero]
    simp only [← mul_assoc,← sum_mul]
    have g := Readout.dot_self (initial fair r).amp
    rw [(initial fair r).unit,Complex.ofReal_one] at g
    rw [show ∑ t, conj ((initial fair r).amp t) * (initial fair r).amp t = 1 from g,one_mul]
  rw [← expected,d,self]

theorem split_field (u : Joint X) (L : Ket Label) :
    field L (w+u) + field L (w-u) = 2 * (field L w + field L u) := by
  have a (i k j) : diff L (w+u) i k j = diff L w i k j + diff L u i k j := by
    simp only [diff,Pi.add_apply,smul_add]; abel
  have b (i k j) : diff L (w-u) i k j = diff L w i k j - diff L u i k j := by
    simp only [diff,Pi.sub_apply,smul_sub]; abel
  simp only [field,a,b,← add_div,← sum_add_distrib,combine]
  simp only [sum_add_distrib,← mul_sum]
  ring

theorem parity :
    4 * field (initial fair r) w =
      total (w-mirror w) + field (initial fair r) (w+mirror w) := by
  have a := split_field w (mirror w) (initial fair r)
  have k : ∀ i j x, (w-mirror w) (opposite i) j x = -(w-mirror w) i j x := by
    simp only [mirror,Pi.sub_apply,twice_opposite _,neg_sub,implies_true]
  rw [mirrored,odd _ _ k] at a
  linarith

end ClockNetwork.Notebook
