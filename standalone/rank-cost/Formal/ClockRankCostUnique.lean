import Formal.ClockRankCostTrivial

/-!
Power-law exponents are unique. This identifies the full
visible rank from previously established matching bounds, without
requiring a second symbolic enumeration of every matrix entry.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RankCost
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {X : Type} [Fintype X] {H P : Operator X}

variable {r k : ℕ}

theorem compare (g : Scaling H P r) (h : Scaling H P k) : r ≤ k := by
  by_contra! v
  obtain ⟨c,_,p,_,a⟩ := g
  obtain ⟨_,C,_,q,b⟩ := h
  let t := min (1/2:ℝ) (c/(2*C))
  have x : 0 < t := by unfold t; positivity
  have y : t ≤ 1/2 := min_le_left _ _
  have z : t * (2*C) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have i : 0 < t^2 := by positivity
  have j : t^2 ≤ 1/2 := by nlinarith
  have l := (a _ i j).2.1
  have u := (b _ i j).2.2
  rw [Real.sqrt_sq x.le] at l u
  have d := pow_le_pow_of_le_one x.le (by linarith : t ≤ 1) (show k+1 ≤ r from v)
  have e := l.trans (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg _))
  rw [pow_succ t k,← mul_assoc] at e
  have f := e.trans (mul_le_mul_of_nonneg_right u x.le)
  linarith only [z,f,p]

theorem unique (g : Scaling H P r) (h : Scaling H P k) : r = k :=
  le_antisymm (compare g h) (compare h g)

theorem twice (m : Storage.order H P k) : Scaling H P (2*k) := by
  obtain ⟨c,C,p,q,a⟩ := m
  refine ⟨c,C,p,q,fun ε i j => ?_⟩
  obtain ⟨v,w⟩ := a ε i j
  rw [pow_mul,Real.sq_sqrt i.le]
  exact ⟨⟨v,fun _ z => Nat.sInf_le z⟩,w⟩

end ClockNetwork.RankCost
