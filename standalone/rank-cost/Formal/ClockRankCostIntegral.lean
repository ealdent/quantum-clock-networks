import Formal.ClockRankCostSplit

/-!
Clear the finitely many rational denominators separately
for each axis. There is no hypothesis about an energy spacing
or the algebraicity of the input levels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RankCost
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {X : Type} [Fintype X] {H P : Operator X}
variable {I : Type} [Fintype I]

theorem clear (q : I → ℚ) (x : ℝ) :
    ∃ (y : ℝ) (a : I → ℤ), ∀ i, (q i:ℝ) * x = (a i:ℝ) * y := by
  let D := ∏ i, (q i).den
  have nz : 0 < (D:ℝ) := by
    exact_mod_cast (show 0 < D from prod_pos (fun i _ => (q i).den_pos))
  have den (i : I) : (q i).den ∣ D :=
    dvd_prod_of_mem (fun j => (q j).den) (mem_univ i)
  choose k e using den
  refine ⟨x/D,fun i => (q i).num * (k i:ℤ),fun i => ?_⟩
  have p : 0 < ((q i).den:ℝ) := by exact_mod_cast (q i).den_pos
  have u : (D:ℝ) = (q i).den * (k i:ℝ) := by exact_mod_cast e i
  rw [Rat.cast_def,Int.cast_mul,Int.cast_natCast]
  field_simp
  rw [u]
  ring

theorem integral (s : SymmetricOp H) (E : I → ℝ) (d : ∀ i, E i ∈ space H P) :
    ∃ (u : Fin (rank H P) → ℝ) (a : I → Fin (rank H P) → ℤ),
      ∀ i, E i = ∑ j, (a i j:ℝ) * u j := by
  let V := space H P
  letI : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (finite s P)
  let B := Module.finBasis ℚ V
  let v (i : I) : V := ⟨E i,d i⟩
  choose u a h using fun j => clear (fun i => B.repr (v i) j) (B j).val
  refine ⟨u,fun i j => a j i,fun i => ?_⟩
  have z := congrArg (Subtype.val : V → ℝ) (B.sum_repr (v i))
  rw [Submodule.coe_sum] at z
  refine z.symm.trans (sum_congr rfl ?_)
  intro j _
  rw [Submodule.coe_smul,Rat.smul_def]
  exact h j i

end ClockNetwork.RankCost
