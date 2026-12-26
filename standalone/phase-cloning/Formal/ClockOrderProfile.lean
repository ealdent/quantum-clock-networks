import Formal.ClockOrderCount
import Formal.ClockWallModes

/-!
Parameterize every ground amplitude by its value at the blank ring
with the same colors. The local actions then fix the amplitude under
the exact reversal. No coprimality or choice of ground ray is assumed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

open Wall
abbrev StateSpace (n q : ℕ) [NeZero n] [Fact (2 < n)] := Space n q Unit
abbrev Wave (n q : ℕ) [NeZero n] [Fact (2 < n)] := StateSpace n q → ℂ

def attach (u : Wave n q) (z : Point n q) := if z.2 = false then u z.1 else 0

variable (S : Split n) (u : Wave n q)
variable {x : Rows n} {t : ZMod n}

def atBlank (t : ZMod n) (c : ZMod q) := u (Wall.origin t c Unit)
def clean := ∀ z, ¬Legal (fixed (graph n)) z → u z = 0
def constant := ∀ a b, Bond (fixed (graph n)) a b → u a = u b

theorem dead (z : Point n q) (d : ¬live z) (k : clean u) : attach u z = 0 := by
  by_cases h : z.2 = false
  · exact (if_pos h).trans (k _ (fun b => d ⟨h,b⟩))
  exact if_neg h

variable (e : (n:ZMod q) ≠ 0) (k : constant u)
include e k

theorem same_value (c : ZMod q) (v : Valid (fixed (graph n)) t x) :
    u (texture t c,x) = atBlank u t c := Wall.to_blank _ (one t c e) v u k

theorem at_partner (c : ZMod q) (v : Valid (fixed (graph n)) t x)
    (a : available S (t,x)) :
    attach u (reverse S ((texture t c,x),false)) = u (texture t c,x) := by
  have b : x (go (S.side t) t) ≠ none := a
  rw [exchange c e v (S:=S) rfl b,attach,if_pos rfl]
  have d := same_value u e k (start (S.side t) c) (reroot v b)
  exact d.trans ((k _ _ (link (S.side t) t c e)).symm.trans (same_value u e k c v).symm)

open scoped ComplexConjugate
theorem fringe (a : clean u) (c : ZMod q) (v : Valid (fixed (graph n)) t x) :
    (conj (u (texture t c,x)) * attach u (reverse S ((texture t c,x),false))).re =
    (if available S (t,x) then (1:ℝ) else 0) * Complex.normSq (atBlank u t c) := by
  by_cases m : available S (t,x)
  · rw [if_pos m,one_mul,at_partner S u e k c v m,mul_comm,Complex.mul_conj,
      Complex.ofReal_re,same_value u e k c v]
  rw [if_neg m,dead _ _ (missed _ v m) a,mul_zero,Complex.zero_re,zero_mul]

variable [NeZero q]
omit e k in
theorem unit : weight (attach u) = weight u := by
  simp [weight,Fintype.sum_prod_type,attach]

omit e k in
theorem born :
    signs S (attach u) = ∑ z, parity S (z,false) * Complex.normSq (u z) := by
  rw [signs,Fintype.sum_prod_type]
  simp [attach]

omit e k in
theorem interference :
    overlap S (attach u) = ∑ z, (conj (u z) * attach u (reverse S (z,false))).re := by
  rw [overlap,Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_bool,show attach u (z,true) = 0 from if_neg (by decide : true ≠ false)]
  simp only [map_zero,zero_mul,Complex.zero_re,zero_add]
  rfl

end ClockNetwork.OrderBell
