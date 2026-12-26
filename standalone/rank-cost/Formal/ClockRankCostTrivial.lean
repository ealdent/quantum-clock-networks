import Formal.ClockRankCostZero

/-!
A commuting binary projector can be read exactly with one
reference level. A normalized reference excludes dimension zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RankCost
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {X : Type} [Fintype X] {H P : Operator X}

open Witness

def single : Reference Unit where
  law := 0
  herm u v := by simp [dot]
  state _ := 1
  normalized := by simp [weight]

theorem direct (b : Sharp P) (c : Commute H P) : reads H P single 0 := by
  refine ⟨joined P 0,Reservoir.free_effect P (yes_effect b),
    lift_commute _ _ _ _ c (Commute.zero_right _),?_⟩
  intro u
  rw [mean,Universal.tensor_left,dot_product,dot_self,single.normalized,Complex.ofReal_one,
    mul_one,mean,sub_self,abs_zero,zero_mul]

theorem unit_cost (s : SymmetricOp H) (b : Sharp P) (q : rank H P = 0)
    {ε : ℝ} (e : 0 ≤ ε) : IsLeast (sizes H P ε) 1 := by
  refine ⟨by simpa using eligible single (widen (direct b ((commuting s).mp q)) e),?_⟩
  rintro n ⟨Y,f,r,rfl,_⟩
  apply Nat.one_le_iff_ne_zero.mpr
  intro h
  letI := Fintype.card_eq_zero_iff.mp h
  have w := r.normalized
  simp [weight] at w

theorem perfect_iff (s : SymmetricOp H) (b : Sharp P) :
    (sizes H P 0).Nonempty ↔ rank H P = 0 := by
  constructor
  · intro h
    by_contra! g
    rw [impossible s b (Nat.pos_of_ne_zero g)] at h
    exact Set.not_nonempty_empty h
  exact fun q => ⟨_,(unit_cost s b q le_rfl).1⟩

end ClockNetwork.RankCost
