import Formal.ClockInterveneMenuRadius
import Formal.ClockInterveneCorner

/-! The only visible change for two Bell pairs is a single conjugate pair of entries of magnitude one quarter. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
namespace Bell
def L : Laws Bool Bool Bool Bool := ⟨charge,charge,charge,charge⟩
abbrev source := pairDM false false
abbrev given := arrange (tensor source source)
abbrev comparison := baseline L source source

theorem proposed : State given := arrange_state (tensor_state (pair_state _ _) (pair_state _ _))
theorem rival : State comparison := (admitted L (pair_state _ _) (pair_state _ _)).1

def x : Box := (up,up)
def y : Box := (down,down)

theorem order_cut :
    cut (sumLaw L.firstSite L.secondSite) given = arrange PairTest.shadow := by
  funext u v
  simp only [given,arrange,cut,energies,target,twins,PairTest.shadow,source]
  rfl

theorem delta (i j : Box) :
    view L.firstSite L.secondSite given i j - view L.firstSite L.secondSite comparison i j =
    (1/4:ℂ) * (offsetAt x y i j + offsetAt y x i j) := by
  rw [← remove L.firstSite L.secondSite given,order_cut]
  have b := shadow_difference (order i) (order j)
  rw [washed_eq] at b
  have c : corner (order i) (order j) = offsetAt x y i j + offsetAt y x i j := by
    have xl (m : Box) : order m = slot low ↔ m = x := by
      change order m = order x ↔ m = x
      exact order.injective.eq_iff
    have yl (m : Box) : order m = slot high ↔ m = y := by
      change order m = order y ↔ m = y
      exact order.injective.eq_iff
    simp only [corner,offsetAt,xl,yl]
  rw [c,ofReal_div,ofReal_one,ofReal_ofNat] at b
  rw [shown,shown]
  split
  · exact b
  next ne =>
    have k : L.sameLocal x y := by norm_num [x,y,L,Laws.sameLocal,Laws.firstSite,Laws.secondSite,
      up,down,sumLaw,charge]
    have a : ¬(i = x ∧ j = y) := by rintro ⟨rfl,rfl⟩; exact ne k
    have d : ¬(i = y ∧ j = x) := by rintro ⟨rfl,rfl⟩; exact ne ⟨k.1.symm,k.2.symm⟩
    simp [offsetAt,a,d]

theorem value (T : Table Box) :
    weight (view L.firstSite L.secondSite given) T -
    weight (view L.firstSite L.secondSite comparison) T =
      (1/4:ℂ) * (T y x + T x y) := by
  rw [← difference_weight]
  simp only [weight,Pi.sub_apply,delta,offsetAt,ite_and,mul_add,add_mul,sum_add_distrib]
  simp

theorem ceiling {T : Table Box} (e : Binary T) :
    |(weight (view L.firstSite L.secondSite given) T).re -
      (weight (view L.firstSite L.secondSite comparison) T).re| ≤ 1/4 := by
  have p := (abs_re_le_norm _).trans (half_effect e (by decide : y ≠ x))
  have q := (abs_re_le_norm _).trans (half_effect e (by decide : x ≠ y))
  rw [← sub_re,value,one_div,mul_re,add_re]
  norm_num
  rw [abs_le] at p q ⊢
  constructor <;> linarith

theorem any_event [Fintype O] {f : Policy Box O} {E : List O → Table Box}
    (h : localPolicy L.firstSite L.secondSite f)
    (g : ∀ pre, instrument (f pre)) (e : ∀ pre, Binary (E pre))
    (k : ∀ pre, accessible L.firstSite L.secondSite (E pre)) (n : ℕ) :
    |(run f E n [] given).re - (run f E n [] comparison).re| ≤ 1/4 := by
  obtain ⟨T,t,a⟩ := reduce g e n []
  rw [← same_run h k n [] given,← same_run h k n [] comparison,a,a]
  exact ceiling t

theorem every_cell (p : Settings L) : |rates L given p - rates L comparison p| ≤ 1/4 := by
  have h := conserving p.1 p.2
  have t := ceiling h.1
  rw [visible_weight h.2,visible_weight h.2] at t
  exact t

end Bell
end Menu

end ClockNetwork.Intervene.Visibility
