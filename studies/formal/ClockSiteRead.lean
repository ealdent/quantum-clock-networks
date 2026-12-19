import Formal.ClockSiteExchange

/-!
Expand the physical correlation with both settings freely chosen.
The single flips give zero. For a ground wave the double flip gives
the original amplitude. It vanishes for a fixed order.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

open scoped ComplexConjugate
variable (i : ZMod n) (v : Directions) (u : Wave n q) (b : ℝ)

def relation := ∀ z, u z ≠ 0 → activePair i z.2 → u (both i z) = b * u z

theorem ground (e : (n:ZMod q) ≠ 0) (w : OrderBell.clean u) (h : OrderBell.constant u) :
    relation i u 1 := by
  intro z k a
  rw [Complex.ofReal_one,one_mul]
  exact matched e (by by_contra d; exact k (w _ d)) a h

theorem oriented (w : OrderBell.clean u) (p : Compatible u) :
    relation i u 0 := by
  intro z k a
  rw [Complex.ofReal_zero,zero_mul]
  by_contra d
  have f : Wall.Legal (fixed (graph n)) z := by by_contra s; exact k (w _ s)
  rcases opposite f a with ⟨r,s⟩|⟨r,s⟩ <;> exact p _ _ k d _ _ r s

def cell (x : Rows n) (k l : Bool) :=
  diag false i v k x * diag true (i+1) v l x +
  b * off false i v k x * off true (i+1) v l x

def row (x : Rows n) := Bell.chsh (cell i v b x false false) (cell i v b x false true)
    (cell i v b x true false) (cell i v b x true true)

variable (w : OrderBell.clean u) (m : relation i u b)
include w m

theorem product (z : StateSpace n q) (p : u z ≠ 0) (k l : Bool) :
    (observable false i v k).op ((observable true (i+1) v l).op u) z =
    (cell i v b z.2 k l:ℂ) * u z := by
  have f : Wall.Legal (fixed (graph n)) z := by by_contra d; exact p (w _ d)
  have g (r : Bool) (j : ZMod n) (s : Bool) :
      (off r j v s z.2:ℂ) * u (act r j z) = 0 := by
    by_cases a : eligible r z.2 j
    · rw [solo w f a,mul_zero]
    simp [off,a]
  have h : (off false i v k z.2:ℂ) * off true (i+1) v l z.2 * u (both i z) =
      (off false i v k z.2:ℂ) * off true (i+1) v l z.2 * (b * u z) := by
    by_cases a : eligible false z.2 i
    · by_cases d : eligible true z.2 (i+1)
      · rw [m z p ⟨a,d⟩]
      simp [off,d]
    simp [off,a]
  have d := determined true (i+1) v l (untouched false i z _ (next_ne i).symm).1
  simp only [Bell.Block.value,observable,cell,d.1,d.2,Complex.ofReal_add,Complex.ofReal_mul]
  unfold both at h
  linear_combination (diag false i v k z.2:ℂ) * g true (i+1) l +
    (diag true (i+1) v l z.2:ℂ) * g false i k + h

variable [NeZero q]

theorem correlation (k l : Bool) : Bell.corr (protocol i v) u k l =
    ∑ z, cell i v b z.2 k l * Complex.normSq (u z) := by
  rw [Bell.corr,Bell.avg,Readout.dot,Complex.re_sum]
  refine sum_congr rfl fun z _ => ?_
  change (conj (u z) * (observable false i v k).op ((observable true (i+1) v l).op u) z).re = _
  by_cases p : u z = 0
  · simp [p]
  rw [product i v u b w m _ p,mul_left_comm,mul_comm (conj (u z)),Complex.mul_conj,
    ← Complex.ofReal_mul,Complex.ofReal_re]

theorem total : Bell.score (protocol i v) u =
    ∑ z, row i v b z.2 * Complex.normSq (u z) := by
  simp only [Bell.score,correlation i v u b w m,row,Bell.chsh,sub_mul,add_mul,
    sum_add_distrib,sum_sub_distrib]

end ClockNetwork.EdgeBell
