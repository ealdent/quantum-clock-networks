import Formal.ClockPairSeeds
import Formal.ClockOrderResult

/-!
Extend an arbitrary complex function of wall and color to be
constant on the valid records there and zero elsewhere. No equality
between distinct blank records is assumed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable (e : (n:ZMod q) ≠ 0) (w : Wall.Index n q → ℂ)
def fill : Wave n q := Wall.mode (fixed (graph n)) w

omit [NeZero q] in
theorem filled : OrderBell.clean (fill w) := fun _ h => if_neg h

include e
omit [NeZero q] in
theorem value {t : ZMod n} {x : Rows n} (c : ZMod q) (v : Valid (fixed (graph n)) t x) :
    fill w (Wall.texture t c,x) = w (t,c) :=
  (Wall.placed_mode (fixed (graph n)) e w (t,c) x).trans (if_pos v)

theorem sum_layers (d : StateSpace n q → ℝ) (f : State (graph n) Unit → ℝ)
    (g : Wall.Index n q → ℝ) (m : ℝ) (a : ∀ z, ¬ Wall.Legal (fixed (graph n)) z → d z = 0)
    (b : ∀ (c : ZMod q) t (x : Rows n), Valid (fixed (graph n)) t x →
      d (Wall.texture t c,x) = f (t,x) * g (t,c))
    (h : ∀ t, ∑ j, f (Circle.choose t j).val = m) :
    ∑ z, d z = m * ∑ r, g r := by
  rw [reindex e d a,Fintype.sum_prod_type]
  conv_rhs => rhs; rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← h t,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have v := b c _ _ (Circle.choose t j).property
  exact v.trans (congrArg (fun k => f (Circle.choose t j).val * g (k,c)) (location t j))

theorem mass :
    weight (fill w) = Circle.multiplicity n * weight w := by
  apply sum_layers e _ (fun _ => 1) (fun r => Complex.normSq (w r))
  · intro z k; rw [filled w _ k,map_zero]
  · intro c t x v; rw [one_mul,value e w _ v]
  intro t
  rw [sum_const,card_univ,Fintype.card_option,gap_count,nsmul_eq_mul,mul_one,Nat.cast_add,
    Nat.cast_one,Circle.multiplicity]

variable (S : Split n)
theorem parity_sum :
    signs S (attach (fill w)) = (Circle.multiplicity n - 2) * weight w := by
  rw [born]
  apply sum_layers e _ (fun a => if a.2 a.1 = none then -1 else 1)
    (fun r => Complex.normSq (w r))
  · intro z k; rw [filled w _ k,map_zero,mul_zero]
  · intro c t x v; rw [parity,zz S v,value e w c v]
  intro t
  refine Eq.trans ?_ (sum_diagonal t)
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  rw [location]

open scoped ComplexConjugate
theorem exchange_sum : overlap S (attach (fill w)) =
    (Circle.multiplicity n - n) * linked S w := by
  rw [interference]
  apply sum_layers e _ (fun a => if OrderBell.available S a then 1 else 0)
    (fun r => (conj (w r) * w (mate S r)).re)
  · intro z k; rw [filled w _ k,map_zero,zero_mul,Complex.zero_re]
  · intro c t x v
    by_cases a : OrderBell.available S (t,x)
    · have d : x (go (S.side t) t) ≠ none := a
      rw [if_pos a,one_mul,value e w c v,exchange c e v (S:=S) rfl d,OrderBell.attach,if_pos rfl]
      dsimp only [moved]
      rw [value e w _ (reroot v d)]
      rfl
    rw [if_neg a,zero_mul,dead _ _ (missed _ v a) (filled w),mul_zero,Complex.zero_re]
  exact fun t => sum_available t S

theorem mode_stats :
    signs S (attach (fill w)) = zzRate n * weight (fill w) ∧
    overlap S (attach (fill w)) = xxRate n * weight (fill w) -
      (Circle.multiplicity n - n) * matching S w / 2 := by
  rw [parity_sum e,exchange_sum e,matched,mass e,zzRate,xxRate]
  have h := multiplicity_pos n
  constructor <;> field_simp

theorem correction :
    0 ≤ xxRate n * weight (fill w) - overlap S (attach (fill w)) ∧
    xxRate n * weight (fill w) - overlap S (attach (fill w)) ≤
      Circle.multiplicity n * Wall.kinetic w := by
  have p : 3 ≤ (n:ℝ) := by exact_mod_cast (show 3 ≤ n from (Fact.out : 2 < n))
  have d : 0 ≤ Circle.multiplicity n - n := by
    unfold Circle.multiplicity
    nlinarith [choose_two n]
  rw [(mode_stats e w S).2,sub_sub_cancel]
  refine ⟨by exact div_nonneg (mul_nonneg d (match_nn ..)) (by norm_num),?_⟩
  have r := mul_le_mul_of_nonneg_left (match_le S w) d
  have h : 0 ≤ (n:ℝ) * Wall.kinetic w :=
    mul_nonneg (Nat.cast_nonneg _) (Readout.positive _)
  linarith

end ClockNetwork.Layer
