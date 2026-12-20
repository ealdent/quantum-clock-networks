import Formal.ClockShellSignWindow

/-!
An elementary finite moment test. Multiply by linear factors to eliminate all unwanted frequencies. The bound counts distinct locations with nonzero coefficients.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLag
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}

def moment (p f : X → ℝ) (n : ℕ) := ∑ i, p i * (f i)^n

def active (p f : X → ℝ) := (univ.filter fun i => p i ≠ 0).image f

theorem size (p f : X → ℝ) : (active p f).card ≤ Fintype.card X :=
  card_image_le.trans (card_le_univ _)

theorem eliminate (h : ∀ j < n, moment p f j = 0) (b : k+s.card < n) :
    ∑ i, p i * (f i)^k * ∏ r ∈ s, (f i-r) = 0 := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [prod_empty,mul_one]
    exact h _ (by simpa using b)
  | @insert r s c ih =>
    rw [card_insert_of_notMem c] at b
    have e (i : X) :
        p i * (f i)^k * ∏ v ∈ insert r s, (f i-v) =
        p i * (f i)^(k+1) * (∏ v ∈ s, (f i-v)) -
        r * (p i * (f i)^k * (∏ v ∈ s, (f i-v))) := by
      rw [prod_insert c,pow_succ]
      ring
    simp only [e,sum_sub_distrib,← mul_sum,ih (show k+1+s.card < n by omega),
      ih (show k+s.card < n by omega),mul_zero,sub_zero]

theorem isolate (h : ∀ j < (active p f).card, moment p f j = 0) (a : ℝ) :
    ∑ i with f i = a, p i = 0 := by
  by_cases u : a ∈ active p f
  · let t := (active p f).erase a
    have e : 0+t.card < (active p f).card := by
      have b := card_pos.mpr (show (active p f).Nonempty from ⟨a,u⟩)
      unfold t
      rw [zero_add,card_erase_of_mem u]
      omega
    have z : (∏ r ∈ t, (a-r)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun r y => sub_ne_zero.mpr (mem_erase.mp y).1.symm)
    apply mul_right_cancel₀ z
    rw [zero_mul,sum_mul,sum_filter]
    refine Eq.trans ?_ (eliminate h e)
    apply sum_congr rfl
    intro i _
    by_cases y : f i=a
    · simp [y]
    by_cases w : p i=0
    · simp [y,w]
    have l : f i ∈ t := mem_erase.mpr ⟨y,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,w⟩,rfl⟩⟩
    rw [if_neg y,prod_eq_zero l (by simp),mul_zero]
  apply sum_eq_zero
  intro i y
  by_contra e
  exact u (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,(mem_filter.mp y).2⟩)

end ClockNetwork.OddLag
