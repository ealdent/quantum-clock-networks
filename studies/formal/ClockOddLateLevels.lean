import Formal.ClockOddLateDistribution

/-!
Translating the spectrum by one embeds the construction in the allowed window. Since the first moment vanishes the shift is exactly the mean, and no two levels coincide.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddLag (moment First)
open UnitaryClock (Model)
open Filter Topology
variable {X : Type} [Fintype X] {p q f g c r : X → ℝ}
variable {d m k n j : ℕ} {t a b : ℝ}

def shifted (c r : X → ℝ) (i : X) := level c r i + 1

omit [Fintype X] in
theorem bounded (b : ∀ i, 0 < r i) (w : ∀ i, r i ≤ 1) (c : X → ℝ) :
    UnitaryClock.Levels (shifted c r) := by
  intro i
  unfold shifted level
  split <;> constructor <;> linarith [b i,w i,Real.pi_gt_three]

omit [Fintype X] in
theorem distinct (h : Function.Injective (square r)) (c : X → ℝ) :
    Function.Injective (shifted c r) := by
  intro i j a
  have t : level c r i = level c r j := add_right_cancel a
  apply h
  rw [← squared c,← squared c,t]

theorem first [Nonempty X] (b : ∀ i, 0 < r i) (h : ∀ i, c i ≠ 0)
    (u : Kernel c (square r) k) :
    First (weights c r) (level c r) k := by
  refine ⟨fun j a => ?_,?_⟩
  · rw [odd b,u.short j a,zero_div]
  rw [odd b]
  exact div_ne_zero u.long (total b h).ne'

theorem center [Nonempty X] (b : ∀ i, 0 < r i) (h : ∀ i, c i ≠ 0)
    (u : Kernel c (square r) k) (a : 0 < k) :
    OddLag.center (weights c r) (shifted c r) = level c r := by
  have v := (first b h u).vanish 0 a
  norm_num [OddLag.moment] at v
  funext i
  simp only [OddLag.center,OddLag.mean,shifted,mul_add,mul_one,sum_add_distrib,
    v,normalized b h,zero_add,add_sub_cancel_right]

theorem design [Nonempty X] (j : Fintype.card X = k+1) (a : 0 < k)
    (b : ∀ i, 0 < r i) (w : ∀ i, r i ≤ 1) (l : Function.Injective r) :
    ∃ p f : X → ℝ, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ UnitaryClock.Levels f ∧
      Function.Injective f ∧ First p (OddLag.center p f) k ∧
      ∀ i, |OddLag.center p f i| = r i := by
  obtain ⟨c,u⟩ := kernel j (nodes b l)
  have h := full j (nodes b l) u
  refine ⟨_,_,positive b h,normalized b h,bounded b w c,distinct (nodes b l) c,?_⟩
  rw [center b h u a]
  refine ⟨first b h u,fun i => ?_⟩
  unfold level
  split <;> simp [abs_of_pos (b i)]

end ClockNetwork.OddLate
