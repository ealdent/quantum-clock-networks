import Formal.ClockRankCostBox

/-!
Decode the fuel of a product state up to one fixed centering
constant. A representative of each distinct fuel gives an injection
into the integer box, including in rank zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RankCost
open Readout Resonance Register Offset Apparatus Grouped

open Reservoir
variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ}
variable (a : I → J → ℤ)

variable {E : I → ℝ} (u : J → ℝ)
variable (w : ∀ i, E i = ∑ j, (a i j:ℝ)*u j)
abbrev Values (n : ℕ) (E : I → ℝ) := Set.range (fuel n E 0)

include w
theorem decode (x : Rack I n) :
    fuel n E 0 x = ∑ j, (digit a x j:ℝ)*u j + ∑ i, E i * (1-step n/2) := by
  have l (i : I) : (E i-0) * position n (x i) =
      E i * ((x i).val:ℝ) + E i * (1-step n/2) := by unfold position Reservoir.level; ring
  rw [fuel]
  simp_rw [l]
  rw [sum_add_distrib]
  congr 1
  simp only [w,digit,Int.cast_sum,Int.cast_mul,Int.cast_natCast,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem number (n : ℕ) [NeZero n] :
    Fintype.card (Values n E) ≤ ((2*width a+1)*n)^Fintype.card J := by
  choose t h using fun y : Values n E => y.property
  let code : Values n E → J → Side (width a) n :=
    fun y j => ⟨digit a (t y) j,small a _ _⟩
  refine (Fintype.card_le_of_injective code ?_).trans (count a)
  intro x y g
  apply Subtype.ext
  rw [← h x,← h y,decode a u w,decode a u w]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [show digit a (t x) j = digit a (t y) j from congrArg Subtype.val (congrFun g j)]

end ClockNetwork.RankCost
