import Formal.ClockPointerSix

/-!
A local change of a setting register from the fair state to either
basis state. Its inverse is the same real reflection. It works even
on arbitrary entangled waves of both memories and the clocks.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

open scoped Real
def half : ℂ := (√(1/2 : ℝ) : ℝ)

theorem fair_amp (k : Bool) : fair.amp k = half := by
  cases k <;> norm_num [fair,coin,half]

theorem half_sq : half * half = 1/2 := by
  rw [half,← Complex.ofReal_mul,← sq,Real.sq_sqrt (by norm_num)]
  norm_num

theorem half_mass : Complex.normSq half = 1/2 := by
  rw [half,Complex.normSq_ofReal,← sq,Real.sq_sqrt (by norm_num)]

def factorAt (k l : Bool) := if l = k then -half else half
def turn (k : Bool) (w : Joint X) : Joint X := fun i j =>
  half • w (k,i.2) j - factorAt k i.1 • w (!k,i.2) j

variable (k : Bool) (w : Joint X)

omit [Fintype X] in
theorem turn_same (a j) : turn k w (k,a) j =
    half • (w (k,a) j + w (!k,a) j) := by
  simp [turn,factorAt,smul_add]

omit [Fintype X] in
theorem turn_other (a j) : turn k w (!k,a) j =
    half • (w (k,a) j - w (!k,a) j) := by
  simp [turn,factorAt,smul_sub]

omit [Fintype X] in
theorem turn_twice : turn k (turn k w) = w := by
  funext ⟨l,a⟩ j x
  have h : l = k ∨ l = !k := by cases l <;> cases k <;> decide
  rcases h with h|h
  · subst l
    rw [turn_same,turn_same,turn_other]
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    linear_combination 2*w (k,a) j x * half_sq
  subst l
  rw [turn_other,turn_same,turn_other]
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  linear_combination 2*w (!k,a) j x * half_sq

theorem turn_pair (a j) :
    weight (turn k w (k,a) j) + weight (turn k w (!k,a) j) =
    weight (w (k,a) j) + weight (w (!k,a) j) := by
  rw [turn_same,turn_other,scaled,scaled,half_mass,← mul_add,combine]
  ring

theorem turn_mass : total (turn k w) = total w := by
  rw [total,total,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.sum_bool,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  cases k
  · rw [add_comm,add_comm (weight (w _ _))]
    exact turn_pair false w a j
  exact turn_pair true w a j

theorem remote_turn (F : Settings X) : turn k (flank F w) = flank F (turn k w) := by
  funext i
  exact (linear F (w (k,i.2)) half (factorAt k i.1) (w (!k,i.2))).symm

omit [Fintype X] in
theorem turn_prepared (r : Ket Bool) (T : Ket Label) (u : Vector X) :
    turn k (preparation (initial fair r) T u) = preparation (initial (clamp k) r) T u := by
  funext ⟨i,a⟩ j x
  by_cases h : i = k
  · subst i
    simp only [turn,preparation,calibrated,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
      fair_amp,clamp,if_true,factorAt]
    linear_combination 2*(front r a*T.amp j*u x) * half_sq
  simp only [turn,preparation,calibrated,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    fair_amp,clamp,if_neg h,if_neg (Ne.symm h),factorAt]
  ring

end ClockNetwork.Notebook
