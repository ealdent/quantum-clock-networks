import Formal.ClockOrderMismatch
import Formal.ClockTally
import Formal.ClockPoincare

/-!
Counting at fixed root and color. Exactly n of the B arm choices lack
a matched pair, including the all-blank choice. At one of those choices
the two parity signs disagree. These counts require no symmetry of the
amplitudes between different roots.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable (t : ZMod n) (r : Bool) (S : Split n)

omit [NeZero n] [Fact (2 < n)] in
theorem arm_empty (n : ℕ) (h : 0 < n) : (∑ g : Gap n, if lo g = 0 then (1:ℝ) else 0) = n-1 := by
  have k (m : ℕ) : (∑ i : Fin m, if i.val = 0 then (1:ℝ) else 0) =
      1 - (if m = 0 then 1 else 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j = 0 then (1:ℝ) else 0)]
    cases m <;> simp
  rw [Fintype.sum_sigma]
  simp only [lo,k]
  rw [Fin.sum_univ_eq_sum_range (fun j => 1 - (if j = 0 then (1:ℝ) else 0)),
    sum_sub_distrib]
  simp [h]

theorem good_count :
    (∑ g : Gap n, if word t g (go r t) ≠ none then (1:ℝ) else 0) = Circle.multiplicity n - n := by
  have h (f : Gap n ≃ Gap n) (a : ∀ g, word t g (go r t) ≠ none ↔ lo (f g) ≠ 0) :
      (∑ g : Gap n, if word t g (go r t) ≠ none then (1:ℝ) else 0) = Circle.multiplicity n - n := by
    have k (g) : (if word t g (go r t) ≠ none then (1:ℝ) else 0) =
        1 - (if lo (f g) = 0 then (1:ℝ) else 0) := by
      by_cases b : lo (f g) = 0
      · rw [if_neg (mt (a g).mp (not_not.mpr b)),if_pos b,sub_self]
      rw [if_pos ((a g).mpr b),if_neg b,sub_zero]
    simp only [k,sum_sub_distrib]
    rw [Equiv.sum_comp f (fun g => if lo g = 0 then (1:ℝ) else 0),arm_empty n
      (Nat.pos_of_ne_zero (NeZero.ne _)),sum_const,card_univ,gap_count,nsmul_eq_mul,
      Circle.multiplicity]
    ring
  cases r
  · apply h (Equiv.refl _)
    intro g
    have d := margins g
    simp only [word_active,openAt,go,Bool.false_eq_true,if_false,next_pos,Equiv.refl_apply]
    omega
  apply h (⟨mirror,mirror,mirror_twice,mirror_twice⟩ : Gap n ≃ Gap n)
  intro g
  have d := margins g
  have a := pos_rev (next_ne (t-1))
  rw [next_pos,sub_add_cancel] at a
  rw [word_active,openAt]
  change pos t (t-1) ≤ lo g ∨ hi g < pos t (t-1) ↔ n-1-hi g ≠ 0
  omega

theorem sum_available :
    (∑ j, if available S (choose t j).val then (1:ℝ) else 0) = Circle.multiplicity n - n := by
  rw [Fintype.sum_option]
  have d : ¬ available S (choose t none).val := not_not.mpr rfl
  rw [if_neg d,zero_add,← good_count t (S.side t)]
  refine sum_congr rfl fun g _ => ?_
  by_cases k : word t g (go (S.side t) t) ≠ none
  · rw [if_pos (show available S (choose t (some g)).val from k),if_pos k]
  rw [if_neg (show ¬ available S (choose t (some g)).val from k),if_neg k]

theorem sum_diagonal :
    (∑ j, if (choose t j).val.2 t = none then (-1:ℝ) else 1) = Circle.multiplicity n - 2 := by
  have k (g : Gap n) : (choose t (some g)).val.2 t ≠ none :=
    (word_active ..).mpr (Or.inl (by rw [here]; exact Nat.zero_le _))
  rw [Fintype.sum_option]
  simp only [if_neg (k _),sum_const,card_univ,gap_count,nsmul_eq_mul,Circle.multiplicity]
  rw [if_pos (show (choose t none).val.2 t = none from rfl)]
  ring

end ClockNetwork.OrderBell
