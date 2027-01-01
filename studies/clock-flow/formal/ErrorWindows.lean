import ClockFlow.Packing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Add the local energy charges. The allowed multiplicity depends
on the unknown calibration error D, not on a derivative of the clock. -/
noncomputable section
namespace ClockFlow.Golden
open Finset
variable {a x y r : ℝ} {n j : ℕ}
open MeasureTheory
variable {D : ℝ} {H : ℝ → ℝ}

def box (z d : ℝ) := Set.Ioc (z-d) (z+d)
def domain := Set.Ioc (-1:ℝ) 5
def energy (H : ℝ → ℝ) := ∫ y in domain, H y

structure Budget (r : ℝ) (H : ℝ → ℝ) : Prop where
  cont : Continuous H
  pos : ∀ x, 0 ≤ H x
  small : energy H ≤ r^10

theorem Budget.inside (b : Budget r H) {s : Set ℝ} (sub : s ⊆ domain) :
    (∫ y in s, H y) ≤ r^10 := by
  refine le_trans ?_ b.small
  unfold energy
  exact setIntegral_mono_set b.cont.integrableOn_Ioc
    (Filter.Eventually.of_forall b.pos) (Filter.Eventually.of_forall sub)

def charge (H : ℝ → ℝ) (z d : ℝ) := ∫ y in box z d, H y

theorem Ratio.charges (g : Ratio a) (x : ℝ) (w : n*r^2 ≤ 24)
    (z : ℕ → ℝ) (b : Budget r H) {d : ℝ} (p : 0 ≤ d)
    (k : ∀ i ∈ range n, box (z i) d ⊆ domain)
    (e : ∀ i ∈ range n, |z i-walk a i x| ≤ D) (dp : 0 ≤ D) :
    r^2 * (∑ i ∈ range n, charge H (z i) d) ≤ (r^2+48*(D+d))*r^10 := by
  let F (i : ℕ) := (box (z i) d).indicator H
  have fi (i : ℕ) (_ : i ∈ range n) : IntegrableOn (F i) domain :=
    b.cont.integrableOn_Ioc.indicator measurableSet_Ioc
  have eq : (∑ i ∈ range n, charge H (z i) d) = ∫ y in domain, ∑ i ∈ range n, F i y := by
    rw [integral_finset_sum _ fi]
    apply sum_congr rfl
    intro i hi
    unfold F charge
    rw [setIntegral_indicator (show MeasurableSet (box (z i) d) from measurableSet_Ioc),Set.inter_eq_self_of_subset_right (k i hi)]
  rw [eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left b.small (by positivity : 0 ≤ r^2+48*(D+d)))
  rw [energy,← integral_const_mul,← integral_const_mul]
  apply setIntegral_mono_on
    ((integrable_finset_sum (range n) fi).const_mul _) (b.cont.integrableOn_Ioc.const_mul _) measurableSet_Ioc
  intro y _
  have c := g.count x y w (add_nonneg dp p)
  have l : (∑ i ∈ range n, F i y) ≤
      ∑ i ∈ range n, if |walk a i x-y| ≤ D+d then H y else 0 := by
    apply sum_le_sum
    intro i hi
    unfold F
    by_cases m : y ∈ box (z i) d
    · have v : |z i-y| ≤ d := by
        obtain ⟨s,t⟩ := m
        rw [abs_le]
        constructor <;> linarith
      have f : |walk a i x-y| ≤ D+d := (abs_sub_le (walk a i x) (z i) y).trans
        (add_le_add (by rw [abs_sub_comm]; exact e i hi) v)
      rw [Set.indicator_of_mem m,if_pos f]
    · rw [Set.indicator_of_notMem m]
      split <;> simp [b.pos]
  rw [← sum_filter,sum_const,nsmul_eq_mul] at l
  exact (mul_le_mul_of_nonneg_left l (sq_nonneg _)).trans
    (by rw [← mul_assoc,mul_comm (r^2)]; exact mul_le_mul_of_nonneg_right c (b.pos y))

end ClockFlow.Golden
