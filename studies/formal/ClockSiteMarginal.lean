import Formal.ClockSiteTable

/-!
Summing over the incoming colors makes the seed probability
independent of position. This includes arbitrary coherent choices
within a degenerate ground space. No average over tested bonds.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

def volume (n : ℕ) : ℝ := n * Circle.multiplicity n

omit [NeZero n] [Fact (2 < n)] in
theorem volume_pos {n : ℕ} (p : 0 < n) : 0 < volume n :=
  mul_pos (by exact_mod_cast p) (multiplicity_pos n)

def picturesSum (f : Rows n → ℝ) :=
  ∑ t : ZMod n, ∑ j : Option (Gap n), f (Circle.choose t j).val.2

variable [NeZero q] (u : Wave n q)
def marginal (t : ZMod n) := ∑ c : ZMod q, Complex.normSq (atBlank u t c)

variable (e : (n:ZMod q) ≠ 0) (p : OrderBell.constant u)
include e p

theorem advance_mass (t : ZMod n) : marginal u t = marginal u (t+1) := by
  have f (c : ZMod q) : atBlank u t c = atBlank u (t+1) (c+1) :=
    p _ _ (link false t c e)
  simp only [marginal,f]
  exact Equiv.sum_comp (Equiv.addRight 1) (fun c => Complex.normSq (atBlank u (t+1) c))

theorem uniform_mass (t : ZMod n) : marginal u t = marginal u 0 := by
  have h (k : ℕ) : marginal u k = marginal u 0 := by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ j ih => rw [Nat.cast_succ,← advance_mass u e p,ih]
  simpa using h t.val

variable (a : OrderBell.clean u) (s : weight u = 1)
include a s

theorem normalization : marginal u 0 * volume n = 1 := by
  rw [← s,measure e u a p,baseWeight,sum_comm]
  change _ = Circle.multiplicity n * ∑ t, marginal u t
  simp only [uniform_mass u e p,sum_const,card_univ,ZMod.card,nsmul_eq_mul,volume]
  ring

theorem marginal_law (f : Rows n → ℝ) :
    (∑ z, f z.2 * Complex.normSq (u z)) = picturesSum f / volume n := by
  have k (c : ZMod q) (t : ZMod n) (j : Option (Gap n)) :
      u (Wall.put c (Circle.choose t j).val) = atBlank u t c := by
    have r := same_value u e p c (Circle.choose t j).property
    exact r.trans (congrArg (fun l => atBlank u l c) (location ..))
  rw [reindex e _ (fun z d => by rw [a z d,map_zero,mul_zero])]
  simp only [k]
  rw [sum_comm]
  have d : marginal u 0 = 1 / volume n := (eq_div_iff
    (volume_pos (Nat.pos_of_ne_zero (NeZero.ne n))).ne').mpr (normalization u e p a s)
  have l (t) : (∑ c, Complex.normSq (atBlank u t c)) = 1 / volume n :=
    (uniform_mass u e p t).trans d
  rw [picturesSum,Finset.sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  change (∑ c, f (Circle.choose t j).val.2 * Complex.normSq (atBlank u t c)) = _
  rw [← mul_sum,l,mul_one_div]

end ClockNetwork.EdgeBell
