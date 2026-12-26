import Formal.ClockOrderLab

/-!
The second lab's reflection anticommutes with its diagonal sign. An
unclassified symbol or an impossible pair of marks never demands an
extra outcome. The auxiliary spin supplies the reflection in this case.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

variable (S : Split n) (r : Bool) (z : Point n q)

theorem sign_unit : sign S r z ^ 2 = 1 := by
  have k (j : ZMod n) : (atSite S r z.1.2 j)^2 = 1 := by
    rw [atSite]; split <;> norm_num
  rw [sign,mul_pow,← prod_pow]
  simp only [k,prod_const_one,mul_one]
  cases r <;> cases e : z.2 <;> norm_num [Bell.sign]

theorem sign_change {i : ZMod n} (h : marked S r z.1.2 i) :
    sign S r (pulse r i z) = -sign S r z := by
  have t : ∏ j ∈ univ.erase i, atSite S r (tap r i z.1.2) j =
      ∏ j ∈ univ.erase i, atSite S r z.1.2 j := by
    apply prod_congr rfl
    intro j k
    simp only [atSite,root_local _ _ (tap_other _ _ _ _ (mem_erase.mp k).1)]
  have a : atSite S r (tap r i z.1.2) i = -atSite S r z.1.2 i := by
    have d := h.2.1
    have f := (retains r i i z.1.2).mpr d
    simp only [atSite,h.1,root_iff _ _ _ d,root_iff _ _ _ f,
      tap_target _ _ _ d.1,true_and]
    split_ifs <;> simp_all only [not_not,neg_neg]
  simp only [sign,pulse]
  rw [← prod_erase_mul univ _ (mem_univ i),t,a,
    ← prod_erase_mul univ (atSite S r z.1.2) (mem_univ i),mul_neg,mul_neg]

theorem anti : sign S true (flip S true z) = -sign S true z := by
  cases e : mark S true z.1.2 with
  | some j =>
    rw [flip,e]
    exact sign_change _ _ _ (chosen _ _ _ e)
  | none =>
    cases a : z.2 <;> simp [flip,e,idle,sign,Bell.sign,a]

variable {x : Rows n} {t : ZMod n} (v : Valid (fixed (graph n)) t x)
include v

theorem single (j : ZMod n) : root x j ↔ j = t ∧ x t ≠ none := by
  constructor
  · rintro ⟨a,h⟩
    by_cases k : j = t
    · exact ⟨k,k ▸ a⟩
    obtain ⟨i,b,_⟩ := v.parent k a
    exact (h _ b).elim
  rintro ⟨rfl,k⟩
  exact ⟨k,fun i h => h (v.empty i)⟩

theorem diagonal (a : Wall.Paint n q) :
    sign S r ((a,x),false) =
    (if r then 1 else -1) * (if S.side t = r ∧ x t ≠ none then -1 else 1) := by
  rw [sign,prod_eq_single t]
  · simp [atSite,single v,Bell.sign]
  · intro j _ k; simp [atSite,single v,k]
  simp

theorem zz (a : Wall.Paint n q) :
    sign S false ((a,x),false) * sign S true ((a,x),false) =
      if x t = none then -1 else 1 := by
  rw [diagonal _ _ v,diagonal _ _ v]
  cases h : S.side t <;> by_cases k : x t = none <;> norm_num [k]

end ClockNetwork.OrderBell
