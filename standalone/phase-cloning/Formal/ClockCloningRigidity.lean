import Formal.ClockCloningSupport

/-!
Equality in the joint-fidelity supporting line fixes every nonzero
row up to a common complex scale. No positivity assumption is made
about the operation amplitudes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}

def perEntry (a : ℝ) (q : ZMod d) := (Witness.price a q)⁻¹ / Witness.count q

theorem entry_pos (h : 0 ≤ a) (q : ZMod d) : 0 < perEntry a q :=
  div_pos (inv_pos.mpr (price_pos h _)) (Nat.cast_pos.mpr (count_pos q))

namespace Piece
variable (A : Piece d)
def Equality (a : ℝ) := A.joint = A.adjusted a * totalPrice d a

theorem forces (h : 0 ≤ a) (e : A.Equality a) (q : ZMod d) :
    A.waste q = 0 ∧ A.total q = A.drift a / (Witness.price a q:ℂ) := by
  have w : ∑ r, A.slack a r = 0 := by
    rw [A.gap h,show A.joint = _ from e,mul_div_cancel_right₀ _ (price_total h).ne',sub_self]
  have f := (sum_eq_zero_iff_of_nonneg (fun r _ => A.slack_nn h r)).mp w q (mem_univ _)
  have p : 0 < (d:ℝ)*(1+a) := mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) (by positivity)
  obtain ⟨t,u⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg p.le (A.waste_nn q))
    (mul_nonneg (price_pos h q).le (Complex.normSq_nonneg _))).mp f
  exact ⟨(mul_eq_zero.mp t).resolve_left p.ne',sub_eq_zero.mp (Complex.normSq_eq_zero.mp
    ((mul_eq_zero.mp u).resolve_left (price_pos h q).ne'))⟩

theorem dictated (h : 0 ≤ a) (e : A.Equality a) (q : ZMod d) :
    A.avg q = A.drift a * (perEntry a q:ℂ) := by
  rw [avg,(A.forces h e q).2,perEntry,Complex.ofReal_div,Complex.ofReal_inv]
  ring

theorem rigid (h : 0 ≤ a) (e : A.Equality a) (q i : ZMod d) :
    A.z q i = if i ∈ A.group q then A.drift a * (perEntry a q:ℂ) else 0 := by
  split
  next k =>
    exact ((A.tight q (A.forces h e q).1).1 _ k).trans (A.dictated h e q)
  exact A.off q i ‹_›

theorem maximal (h : 0 ≤ a) (e : A.Equality a) (p : A.drift a ≠ 0) (q : ZMod d) :
    (A.group q).card = Witness.count q := by
  refine (A.tight q (A.forces h e q).1).2.resolve_right ?_
  rw [A.dictated h e q]
  exact mul_ne_zero p (Complex.ofReal_ne_zero.mpr (entry_pos h q).ne')

end Piece

end ClockNetwork.Cloning
