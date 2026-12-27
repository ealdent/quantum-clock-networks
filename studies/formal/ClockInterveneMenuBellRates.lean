import Formal.ClockInterveneMenuBellBlock

/-! Two of the 36 agreement rates certify the exact best error against every separate stationary pair. Their mean is fixed under the null even if the two rates disagree. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
namespace Bell
def one : Settings L :=
  (⟨(up,down),by norm_num [L,Laws.firstSite,up,down,sumLaw,charge]⟩,
   ⟨(down,up),by norm_num [L,Laws.secondSite,up,down,sumLaw,charge]⟩)

def two := flip one

theorem opposite_mean (f : Settings L → ℝ) :
    residual (clockPart L) f one = (f one + f two - 1)/2 := by
  unfold two residual
  have a : clockPart L (up,down) = clockPart L (down,up) := by
    norm_num [L,clockPart,order,Laws.clocks,sumLaw,charge,up,down]
  have b : clockPart L (up,up) ≠ clockPart L (down,down) := by
    norm_num [L,clockPart,order,Laws.clocks,sumLaw,charge,up,down]
  exact show pairContrast (clockPart L (up,down) = clockPart L (down,up))
      (clockPart L (up,up) = clockPart L (down,down)) (f one) (f (flip one)) = _
    by rw [pairContrast,if_pos a,if_neg b]

theorem half {S : Table Box} (a : State S) (u : quiet L S) :
    (rates L S one + rates L S two)/2 = 1/2 := by
  have h : residual (clockPart L) (rates L S) one = 0 := constant_on (clockPart L) a u one
  rw [opposite_mean] at h
  linarith

theorem stationary {S : Table Box} (a : State S) (u : separateInputs S)
    (e : Invariant (sumLaw L.firstSite L.secondSite) S) :
    (rates L S one + rates L S two)/2 = 1/2 :=
  half a (product_quiet L u e)

theorem readings : rates L given one = 3/4 ∧ rates L given two = 3/4 := by
  have h : up ≠ down := by decide
  simp only [rates,table,rate,one,two,flip,opposite,Equiv.coe_fn_mk,Prod.swap_prod_mk,
    ask,h,Ne.symm h,if_false,both_phases proposed]
  norm_num [given,arrange,tensor,withProgram,order,source,pairDM,outer,bell,up,down,
    sgn,scale_real,scale_sq]

theorem exact_width : width L source source = 1/4 := by
  obtain ⟨p,d⟩ := greatest L source source
  apply le_antisymm
  · rw [d]; exact every_cell p
  have z := cell L source source one
  have m := contrast_value L (pair_state false false) (pair_state false false) one
  rw [← m,opposite_mean,readings.1,readings.2] at z
  norm_num at z
  exact z

theorem threshold (ε : ℝ) :
    (∃ S, State S ∧ separateInputs S ∧ Invariant (sumLaw L.firstSite L.secondSite) S ∧
      ∃ u : Settings L → ℝ, ∀ p,
        |u p - rates L given p| ≤ ε ∧ |u p - rates L S p| ≤ ε) ↔ 1/8 ≤ ε := by
  rw [overlap L (pair_state false false) (pair_state false false),exact_width]
  constructor <;> intro h <;> linarith
end Bell
end Menu

end ClockNetwork.Intervene.Visibility
