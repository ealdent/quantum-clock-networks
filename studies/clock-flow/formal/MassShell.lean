import ClockFlow.PositiveCone
import Mathlib.Data.Real.Sqrt

/-! A joint spectral support closed under addition and boosts.
No spectral density or isolated shell is assumed. -/
noncomputable section
namespace ClockFlow.Wedge
open Real
variable {S : ℝ → ℝ → Prop} {p q a b t u v : ℝ}

namespace Shell
variable (d : Shell S)
include d

theorem entire (h : S p q) (y : 0 < p) (j : 0 < a) (k : a*b=p*q) : S a b := by
  have w := d.boost (a/p) p q (div_pos j y) h
  rwa [div_mul_cancel₀ _ y.ne',show q/(a/p) = b by field_simp; linarith] at w

theorem pair_mass (add : ∀ p q u v, S p q → S u v → S (p+u) (q+v))
    (h : S p q) (x : 0 < p) (y : 0 < q) (l : 0 < t) (k : 4*p*q ≤ t^2) : S t t := by
  let r := √(t^2-4*p*q)
  have m : r^2=t^2-4*p*q := sq_sqrt (sub_nonneg.mpr k)
  have n : 0 ≤ r := sqrt_nonneg _
  have i : 0 < p*q := by positivity
  have j : r < t := by nlinarith
  let a := (t+r)/2
  let b := (t-r)/2
  have c : S a b := d.entire h x (by unfold a; linarith)
    (by unfold a b; nlinarith)
  have e : S b a := d.entire h x (by unfold b; linarith)
    (by unfold a b; nlinarith)
  have w := add a b b a c e
  rwa [show a+b=t by unfold a b; ring,show b+a=t by unfold a b; ring] at w

theorem above (add : ∀ p q u v, S p q → S u v → S (p+u) (q+v))
    (h : S p q) (x : 0 < p) (y : 0 < q) (l : 0 < a) (r : 0 < b)
    (k : 4*p*q ≤ a*b) : S a b := by
  have t : 0 < √(a*b) := by positivity
  have e := sq_sqrt (show 0 < a*b by positivity).le
  exact d.entire (d.pair_mass add h x y t (e.symm ▸ k)) t l (by linarith)

theorem split_mass (h : S p q) (x : 0 < p) (l : p+q < t) :
    ∃ a b, S a b ∧ p<a ∧ a+b<t := by
  let a := p+(t-(p+q))/2
  have k : p < a := by unfold a; linarith
  have t' := x.trans k
  have w : S a (p*q/a) := d.entire h x t' (by field_simp)
  have i : p*q/a ≤ q := by
    rw [div_le_iff₀ t']
    nlinarith [mul_le_mul_of_nonneg_right k.le (d.positive _ _ h).2]
  exact ⟨_,_,w,k,by unfold a; linarith⟩

end Shell
end ClockFlow.Wedge
