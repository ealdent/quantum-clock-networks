import Frontiers.path_capacity.extensions.MixedFailures

/-! A unique design angle balances loss against actual motion. It is specified by an interval and one monotone equation, without a numerical root-finding assumption. -/
namespace MixedDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {C : Clock 2}

open SignalRead DateBit ChosenDate
open Filter Topology

/-- At positive L the useful half-gap is either L itself, or the root
q (1 + (L/x) cos x) = 1 in [L,π/2]. -/
structure Fit (L q x : ℝ) : Prop where
  lo : 0 < L
  keep : 0 < q
  length : L ≤ x
  hi : x ≤ π/2
  ok : q*(1+(L/x)*cos x) ≤ 1
  edge : x = L ∨ 1 ≤ q*(1+(L/x)*cos x)

variable {L q x y : ℝ}

theorem exists_fit (lo : 0 < L) (v : L ≤ π/2) (p : 0 < q) (u : q ≤ 1) :
    ∃ x, Fit L q x := by
  by_cases k : q*(1+cos L) ≤ 1
  · exact ⟨L,lo,p,le_rfl,v,by simpa [div_self lo.ne'] using k,Or.inl rfl⟩
  let f := fun z => q*(1+(L/z)*cos z)
  have c : ContinuousOn f (Set.Icc L (π/2)) := by
    unfold f
    apply continuousOn_const.mul
    exact continuousOn_const.add ((continuousOn_const.div continuousOn_id
      (fun z hz => (lo.trans_le hz.1).ne')).mul Real.continuous_cos.continuousOn)
  have a : 1 ∈ Set.Icc (f (π/2)) (f L) := by
    simp only [Set.mem_Icc,f,cos_pi_div_two,mul_zero,add_zero,mul_one,div_self lo.ne',one_mul]
    exact ⟨u,(lt_of_not_ge k).le⟩
  obtain ⟨x,h,t⟩ := intermediate_value_Icc' v c a
  exact ⟨x,lo,p,h.1,h.2,t.le,Or.inr t.ge⟩

theorem shrinking (lo : 0 < L) (p : 0 < q) (a : 0 < x) (b : x < y) (c : y ≤ π/2) :
    q*(1+(L/y)*cos y) < q*(1+(L/x)*cos x) := by
  have m := strictAntiOn_cos (a:=x) (b:=y) ⟨a.le,by linarith⟩
    ⟨(a.trans b).le,by linarith⟩ b
  have n : 0 ≤ cos y := cos_nonneg_of_mem_Icc ⟨by linarith,c⟩
  exact mul_lt_mul_of_pos_left (add_lt_add_left (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left lo.le a b.le) n)
    (mul_lt_mul_of_pos_left m (div_pos lo a))) _) p

namespace Fit
variable (H : Fit L q x)
include H

theorem pos : 0 < x := H.lo.trans_le H.length

theorem least (g : 0 < y) (k : L ≤ y) (v : q*(1+(L/y)*cos y) ≤ 1) : x ≤ y := by
  rcases H.edge with rfl|m
  · exact k
  by_contra! t
  exact (shrinking H.lo H.keep g t H.hi).not_ge (v.trans m)

theorem unique (K : Fit L q y) : x = y :=
  le_antisymm (H.least K.pos K.length K.ok) (K.least H.pos H.length H.ok)

theorem sender : x = L ↔ q*(1+cos L) ≤ 1 := by
  constructor
  · rintro rfl
    simpa [div_self H.lo.ne'] using H.ok
  intro k
  exact le_antisymm (H.least H.lo le_rfl (by simpa [div_self H.lo.ne'] using k)) H.length

end Fit

end
end MixedDate
