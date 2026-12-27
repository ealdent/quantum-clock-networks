import Formal.ClockCompactGridSpacing

/-!
The complementary energy also lies on the same grid. The ordered, endpoint-constrained construction works at every shorter length simultaneously.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CompactGrid
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

variable {L D : ℕ} {o z : Fin d} {w : Fin d → ℕ}

variable {X Y : I → Fin d}


theorem mesh (p : 0 < D) (o z : Fin d) (w : Fin d → ℕ) :
    FiniteLadder.OnGrid (level D o z w) D := by
  intro i
  rw [level,mul_add]
  split
  · exact ⟨D*i.val + w i,by rw [Nat.cast_add,Nat.cast_mul,mul_div_cancel₀ _ (by positivity)]⟩
  exact ⟨D*i.val,by simp⟩

theorem partner (a : Ladder A B η) (g : FiniteLadder.OnGrid A D) :
    FiniteLadder.OnGrid B D := by
  intro i
  obtain ⟨v,h⟩ := g i
  have u : v ≤ D * (d-1) := by
    have t := mul_le_mul_of_nonneg_left (SumCapacity.bound a i) (Nat.cast_nonneg (α:=ℝ) D)
    rw [h] at t
    exact_mod_cast t
  refine ⟨D*(d-1)-v,?_⟩
  rw [Nat.cast_sub u,Nat.cast_mul,Nat.cast_sub (Nat.succ_le_of_lt
    (Nat.zero_lt_of_lt i.isLt)),Nat.cast_one,← h,← mul_sub,← a.paired]
  ring

theorem construct (q : 2 ≤ d) (r : ℕ) (p : 0 < K) :
    ∃ A B : Fin d → ℝ, Ladder A B (1/K) ∧
      FiniteLadder.OnGrid A (size d r K) ∧ FiniteLadder.OnGrid B (size d r K) ∧
      FiniteLadder.Distinguishes A r := by
  let o : Fin d := ⟨0,by omega⟩
  let z : Fin d := ⟨d-1,by omega⟩
  have a : o.val = 0 := rfl
  have b : 0 < z.val := by dsimp [z];omega
  have e : z.val+1 = d := by dsimp [z];omega
  obtain ⟨v,c,g⟩ := pack (positive d r p) a b r
  have l := ladder p c a e
  have m := mesh (positive d r p) o z v
  exact ⟨_,_,l,m,partner l m,shorter o g⟩

end ClockNetwork.CompactGrid
