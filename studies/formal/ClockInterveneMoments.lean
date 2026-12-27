import Formal.ClockInterveneLine

/-! An elementary finite moment argument groups exactly equal frequencies. A missing rotated frequency is detected by at most twice the number of terms. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Harmonics
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
variable {I : Type}

def part (z c : I → ℂ) (s : Finset I) (v : ℂ) :=
  ∑ i ∈ s, if z i = v then c i else 0

theorem isolate (z : I → ℂ) (v : ℂ) (s : Finset I) (c : I → ℂ)
    (h : ∀ n, n < s.card → signal z c s n = 0) : part z c s v = 0 := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s g =>
    by_cases b : ∀ i ∈ s, z i = v
    · by_cases e : s.Nonempty
      · have f : ∑ i ∈ s, c i = 0 := by simpa [signal] using h 0 (card_pos.mpr e)
        exact (sum_congr (s₁ := s) (s₂ := s) rfl (fun i k => if_pos (b i k))).trans f
      simp [part,not_nonempty_iff_eq_empty.mp e]
    push Not at b
    obtain ⟨i,hi,l⟩ := b
    let t := s.erase i
    have a : i ∉ t := notMem_erase _ _
    have u : insert i t = s := insert_erase hi
    have k : t.card + 1 = s.card := by
      rw [← card_insert_of_notMem a,u]
    let d := fun j => c j*(z j-z i)
    have m : part z d t v = 0 := by
      apply g t (erase_ssubset hi)
      intro n e
      rw [show signal z d t n = _ from (remove z c a n).symm,u,
        h (n+1) (by omega),h n (by omega),mul_zero,sub_zero]
    have r : part z d t v = part z c s v * (v-z i) := by
      conv_rhs => rw [← u,part,sum_insert a,if_neg l,zero_add,sum_mul]
      exact sum_congr rfl fun j _ => by
        by_cases f : z j = v <;> simp [f,d]
    rw [r] at m
    exact (mul_eq_zero.mp m).resolve_right (sub_ne_zero.mpr (Ne.symm l))

variable [Fintype I]

theorem profile {z c : I → ℂ} (a : signal z c univ 0 ≠ 0) :
    ∃ v : ℂ, part z c univ v ≠ 0 := by
  by_contra! n
  apply a
  let tag (i : I) : Set.range z := ⟨_,i,rfl⟩
  simp only [signal,pow_zero,mul_one]
  rw [← sum_fiberwise univ tag]
  refine sum_eq_zero fun v _ => ?_
  rw [sum_filter]
  simpa only [tag,Subtype.ext_iff,part] using n v.val

theorem rotation_closed (z c : I → ℂ) {v : ℂ} (b : part z c univ v ≠ 0)
    {r : ℂ} (w : r ≠ 0) (e : ∀ n, n < 2 * Fintype.card I →
      r^n * signal z c univ n = signal z c univ n) :
    ∃ i, z i = r*v := by
  let f (i : Bool × I) := if i.1 then r*z i.2 else z i.2
  let d (i : Bool × I) := if i.1 then c i.2 else -c i.2
  have u : ∀ n, n < (univ : Finset (Bool × I)).card → signal f d univ n = 0 := by
    intro n h
    have a := e n (by simpa using h)
    rw [signal,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [d,f,if_true,Bool.false_eq_true,if_false,mul_pow,neg_mul,sum_neg_distrib]
    unfold signal at a
    rw [show ∑ i, c i*(r^n * z i^n) = _ from
      (show ∑ i, c i*(r^n * z i^n) = r^n * ∑ i, c i*z i^n by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring),a,add_neg_cancel]
  by_contra! j
  have t := isolate f (r*v) univ d u
  simp only [part,Fintype.sum_prod_type,Fintype.sum_bool,f,d,if_true,
    Bool.false_eq_true,if_false,j,mul_right_inj' w,sum_const_zero,add_zero] at t
  exact b t
end Harmonics
end Decision

end ClockNetwork.Intervene.Visibility
