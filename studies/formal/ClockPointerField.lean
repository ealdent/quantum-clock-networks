import Formal.ClockTwoPointers

/-!
Local fields pin each auxiliary register to a specified normalized
vector before the pointer change of basis. In the measured basis a
change to either field is still entirely at that observer.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

structure Ket (I : Type) [Fintype I] where
  amp : I → ℂ
  unit : weight amp = 1

theorem Ket.start {I : Type} [Fintype I] (p : Ket I) : ∃ i, p.amp i ≠ 0 := by
  by_contra! h
  have d := p.unit
  simp [weight,h] at d

theorem nonnegative (u : Vector X) : 0 ≤ weight u :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

@[simp] theorem null_iff (u : Vector X) : weight u = 0 ↔ u = 0 := by
  rw [weight,sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  simp only [mem_univ,forall_const,Complex.normSq_eq_zero,funext_iff,Pi.zero_apply]

theorem scaled (u : Vector X) (c : ℂ) : weight (c • u) = Complex.normSq c * weight u :=
  weight_scale u c

variable (L : Ket Label) (w : Joint X)
def diff (i k j : Label) := L.amp i • w k j - L.amp k • w i j
def field := (∑ i, ∑ k, ∑ j, weight (diff L w i k j)) / 2

theorem field_nn : 0 ≤ field L w := by
  unfold field
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    nonnegative _) (by norm_num)

theorem field_zero : field L w = 0 ↔ ∀ i k j, L.amp i • w k j = L.amp k • w i j := by
  have h (i k : Label) (_ : k ∈ univ) : 0 ≤ ∑ j, weight (diff L w i k j) :=
    sum_nonneg fun _ _ => nonnegative _
  rw [field,div_eq_zero_iff,or_iff_left (by norm_num),sum_eq_zero_iff_of_nonneg
    (fun i _ => sum_nonneg (h i))]
  simp only [sum_eq_zero_iff_of_nonneg (h _),sum_eq_zero_iff_of_nonneg
    (fun _ _ => nonnegative _),mem_univ,forall_const,null_iff]
  simp only [diff,sub_eq_zero]

theorem remote (F : Settings X) : field L (flank F w) = field L w := by
  have t (i k) : diff L (flank F w) i k = gate F (diff L w i k) :=
    (linear F (w k) (L.amp i) (L.amp k) (w i)).symm
  simp only [field,t,isometry]

variable (M : Experiment X)
theorem first_only : field L (dress M w) = field L (left M.A w) := by
  rw [commute,remote]

theorem second_only :
    field L (reflect (dress M w)) = field L (left M.B (reflect w)) := by
  rw [dress,left,reflect_twice,remote,left,reflect_twice]

end ClockNetwork.Notebook
