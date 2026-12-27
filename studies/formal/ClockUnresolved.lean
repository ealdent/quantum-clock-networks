import Formal.ClockFringe

/-!
Trace the clock readings out as well. The surviving coherence is the
average of the phase difference over a triangle and the free state.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open scoped ComplexConjugate

variable {B : Type} [Fintype B] (z : ℂ) (h : Complex.normSq z = 1)
variable (f : Policy (graph n) B)

def oscillate (z : ℂ) (a b : ℕ) := z^a * conj (z^b)

def residual (n : ℕ) (z : ℂ) :=
  (1 + ∑ g : Gap n, oscillate z (lo g) (n-1-hi g)) / (Circle.multiplicity n:ℂ)

theorem per_word (a : Base n B) (e : ValidAt f a) :
    2 * (pulseState z h f a (true,false) * conj (pulseState z h f a (false,true))) =
      oscillate z (reading a true) (reading a false) / (count f:ℂ) := by
  rw [pulseState,at_valid _ _ _ _ _ e,at_valid _ _ _ _ _ e,phase_reading,phase_reading]
  simp only [twins,Bool.true_eq_false,Bool.false_eq_true,if_false,if_true,
    one_pow,mul_one,one_mul,map_mul,oscillate]
  have p : level f * conj (level f) = 1 / (count f:ℂ) := by
    rw [Complex.mul_conj,level_sq]; push_cast; rfl
  let a1 := z ^ reading a true
  let a2 := conj (z ^ reading a false)
  linear_combination (a1 * a2) * p + (2 * a1 * a2 * level f * conj (level f)) * amp_sq

theorem unresolved :
    fringe (pulseState z h f) (fun _ _ => 1) = residual n z := by
  let P (a : Base n B) := oscillate z (reading a true) (reading a false)
  have e : fringe (pulseState z h f) (fun _ _ => 1) =
      (∑ a : Good f, P (put f a)) / (count f:ℂ) := by
    simp only [fringe,reduce,Complex.ofReal_one,one_mul,mul_sum,sum_div]
    symm
    apply Fintype.sum_of_injective (put f) (put f).injective
    · intro a e
      rw [pulseState,invalid _ _ _ _ _ (mt (valid_range f a).mpr e)]
      simp
    exact fun a => (per_word z h f _ (placed f a)).symm
  rw [e,state_count,← Equiv.sum_comp (refit (track n) f).symm (fun a => P (put f a)),
    ← Equiv.sum_comp (pictures n) (fun a => P (put f ((refit (track n) f).symm a))),
    Fintype.sum_prod_type]
  change (∑ t, ∑ g : Option (Gap n), P (branch f t g)) / (casesCount n:ℂ) = _
  simp only [P,Fintype.sum_option,no_ticks,(lengths _ _ _).1,(lengths _ _ _).2,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,casesCount,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,residual,Circle.multiplicity,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_natCast,show oscillate z 0 0 = 1 by simp [oscillate]]
  rw [mul_div_mul_left _ _ (show (n:ℂ) ≠ 0 by exact_mod_cast NeZero.ne n)]

end ClockNetwork.Hands
