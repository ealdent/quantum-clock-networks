import Formal.ClockSumCapacitySums

/-!
An integer grid on a bounded interval limits the number of distinct sums. This counts the actual denominator, without assuming equally spaced occupied levels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SumCapacity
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

open FiniteLadder
attribute [-instance] Fintype.decidablePiFintype
variable {u : Fin d → Z} {D L : ℕ}


theorem mesh (p : 0 < D) (g : OnGrid A D) (h : ∀ i, A i ≤ L) (n : ℕ) :
    (sums A n).card ≤ n*(D*L)+1 := by
  choose v e using g
  have a (i) : v i ≤ D * L := by
    have b : (v i : ℝ) ≤ ↑(D*L) := by
      rw [← e,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (h i) (by positivity)
    exact_mod_cast b
  let f := fun k : ℕ => (k:ℝ)/D
  have b : sums A n ⊆ (range (n*(D*L)+1)).image f := by
    intro s m
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    refine mem_image.mpr ⟨∑ k, v (x k),mem_range.mpr (Nat.lt_succ_of_le ?_),?_⟩
    · simpa using sum_le_sum (s:=univ) (fun k _ => a (x k))
    dsimp only [f,PhaseDrift.frequency]
    rw [div_eq_iff (by positivity : (D:ℝ) ≠ 0),Nat.cast_sum,sum_mul]
    exact sum_congr rfl fun k _ => by rw [← e,mul_comm]
  exact (card_le_card b).trans (card_image_le.trans (card_range _).le)

theorem lower (h : State ρ) (a : Alphabet F ρ u) (p : 0 < D)
    (g : OnGrid (F ∘ u) D) (l : ∀ i, F (u i) ≤ L) (m : ¬Can F ρ n) :
    d ^ n ≤ ρ.rank ^ n * (n*(D*L)+1) :=
  (count h a m).trans (Nat.mul_le_mul_left _ (mesh p g l n))

theorem limited (h : State ρ) (a : Alphabet F ρ u) (p : 0 < D)
    (g : OnGrid (F ∘ u) D) (l : ∀ i, F (u i) ≤ L)
    (b : ρ.rank ^ n * (n*(D*L)+1) < d ^ n) : Can F ρ n := by
  by_contra m
  exact b.not_ge (lower h a p g l m)

end ClockNetwork.SumCapacity
