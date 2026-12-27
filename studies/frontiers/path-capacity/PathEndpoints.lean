import Frontiers.path_capacity.extensions.ContinuousThree

/-! Two positions that use up the path budget must have the same
states as the true endpoints. The path may pause there for any duration. -/
namespace PathMoments
open Real Matrix SignalInfo SignalRead MeasureTheory Finset PathCode PathQubit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section

namespace Source
variable {d : ℕ} (R : Source Interval d) {L : ℝ} (h : R.budget L)
include h

theorem split (x y z : Interval) (l : x < y) (r : y < z) :
    turn (R.state x) (R.state y) + turn (R.state y) (R.state z) ≤ L := by
  have a : StrictMono ![x,y,z] := Fin.strictMono_iff_lt_succ.mpr (by
    intro i;fin_cases i
    · exact l
    exact r)
  have e := h 2 ![x,y,z] a
  rw [PathCode.cost,Fin.sum_univ_two] at e
  exact e

theorem pin (a b : Interval) (k : a ≤ b) (lo : 0 < L)
    (e : turn (R.state a) (R.state b) = L) :
    R.state a = R.state start ∧ R.state b = R.state finish := by
  have u := k.lt_of_ne (by
    intro t;rw [t,turn_self (R.ps b) (R.tr b)] at e; exact lo.ne e)
  constructor
  · rcases (show start ≤ a from a.property.1).eq_or_lt with f|f
    · rw [f]
    have s := R.split h start a b f u
    exact (same_end (R.ps start) (R.ps a) (R.tr start) (R.tr a)
      (le_antisymm (by linarith) (arccos_nonneg _))).symm
  · rcases (show b ≤ finish from b.property.2).eq_or_lt with f|f
    · rw [f]
    have s := R.split h a b finish u f
    exact same_end (R.ps b) (R.ps finish) (R.tr b) (R.tr finish)
      (le_antisymm (by linarith) (arccos_nonneg _))

end Source

namespace Endpoints
variable {L : ℝ} {n : ℕ} (P : Ensemble (n+1) (Fin 2)) {p : Fin (n+1) → ℝ}

theorem halves (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (l : PathCode.cost P ≤ L) (lo : 0 < L) (hi : L ≤ π/2) (e : P.chi hp = pairInfo (cos L))
    (f : Q → ℝ) : (∑ i, p i * f (P.state i)) = (f (P.state 0) + f (P.state (Fin.last n))) / 2 := by
  obtain ⟨_,b,r⟩ := (classify P hp sp l lo hi).mp e
  have v := (whole P hp sp l lo hi e).1
  let q := fun i => if place P i = 0 then p i else 0
  have a (i) : p i * f (P.state i) =
      q i * f (P.state 0) + (p i - q i) * f (P.state (Fin.last n)) := by
    by_cases c : place P i = 0
    · simp only [q,if_pos c,sub_self,zero_mul,add_zero]
      rw [same_place P i 0 (c.trans (first P).symm)]
    simp only [q,if_neg c,sub_zero,zero_mul,zero_add]
    rw [same_place P i (Fin.last n) (((b i).resolve_left c).trans ((last P).trans v).symm)]
  have k : ∑ i, q i = 1/2 := r
  simp only [a,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,sp,k]
  ring

end Endpoints
end
end PathMoments
