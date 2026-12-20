import Formal.ClockRankCostUpper

/-!
The least dimension is attained. Multiplication by the rth
power of the square root of the error traps it between positive
constants that depend only on the generator and the question.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RankCost
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {X : Type} [Fintype X] {H P : Operator X}

def Scaling (H P : Operator X) (r : ℕ) :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
    IsLeast (sizes H P ε) (least H P ε) ∧
      (least H P ε:ℝ) * (Real.sqrt ε)^r ∈ Set.Icc c C

theorem lower (s : SymmetricOp H) (b : Sharp P) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
      ∀ n ∈ sizes H P ε, c ≤ (n:ℝ) * (Real.sqrt ε)^rank H P := by
  obtain ⟨L,h⟩ := RankCost.links s P
  refine ⟨Storage.price L,Storage.positive L,?_⟩
  rintro ε l n ⟨Y,f,r,rfl,q⟩
  simpa only [Fintype.card_fin] using Storage.dimension L s b h l q

theorem half (s : SymmetricOp H) (b : Sharp P) : Scaling H P (rank H P) := by
  obtain ⟨c,h,v⟩ := lower s b
  obtain ⟨C,w,u⟩ := upper s b
  refine ⟨c,C,h,w,fun ε p q => ?_⟩
  obtain ⟨n,z,m⟩ := u ε p q
  have e := best (show (sizes H P ε).Nonempty from ⟨n,z⟩)
  refine ⟨⟨e,fun _ a => Nat.sInf_le a⟩,v ε p _ e,le_trans ?_ m⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sInf_le z)) (by positivity)

theorem as_power (s : SymmetricOp H) (b : Sharp P) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      ∃ D, IsLeast (sizes H P ε) D ∧ c / (Real.sqrt ε)^rank H P ≤ D ∧
        (D:ℝ) ≤ C / (Real.sqrt ε)^rank H P := by
  obtain ⟨c,C,v,w,u⟩ := half s b
  refine ⟨c,C,v,w,fun ε p q => ?_⟩
  obtain ⟨g,l,r⟩ := u ε p q
  exact ⟨_,g,(div_le_iff₀ (by positivity)).mpr l,(le_div_iff₀ (by positivity)).mpr r⟩

end ClockNetwork.RankCost
