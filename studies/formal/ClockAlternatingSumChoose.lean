import Formal.ClockAlternatingSumOffsets

/-!
Count all distinct-letter subsets instead of all ordered words. Equal baseline sums allow only a short interval of offset totals. A parallel estimate applies to any occupied integer mesh.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.AlternatingSum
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

open SumCapacity (Can Alphabet word)
open GridRadius (Hidden Feasible Best Fits)
attribute [-instance] Fintype.decidablePiFintype
variable {v : Fin d → ℤ} {R D : ℕ} {u : Fin d → Z}
variable {S : Finset (I → Z)} {X Y : I → Z}
variable {P Q : Finset (Fin d)} {U : Matrix Z I ℂ} {V : Matrix I Z ℂ}

variable {A₀ A₁ : I → Fin d}


theorem base (i : P.card = r) : (∑ k ∈ P, k.val) ≤ r*(d-1) := by
  simpa [i] using P.sum_le_card_nsmul Fin.val (d-1) (fun _ _ => by omega)

theorem all (p : 0 < r) (h : r < d) (g : Feasible d r R) :
    d.choose r ≤ (2*r*R+1)*(r*(d-1)+1) := by
  let T := (univ : Finset (Fin d)).powersetCard r
  let s := fun P : Finset (Fin d) => ∑ i ∈ P, i.val
  have b (P) (i : P ∈ T) : s P ∈ range (r*(d-1)+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (base (mem_powersetCard.mp i).2))
  have m := card_le_mul_card_image_of_maps_to b (2*r*R+1) (by
    intro x _
    exact count p h g _ x fun P k => ⟨(mem_powersetCard.mp (mem_filter.mp k).1).2,
      (mem_filter.mp k).2⟩)
  simpa [T,card_powersetCard] using m

theorem mesh (h : State ρ) (a : Alphabet F ρ u) (b : ρ.rank = r) (p : 0 < D)
    (m : ¬Can F ρ r) {L : ℕ} (l : ∀ i, F (u i) ≤ L)
    (c : FiniteLadder.OnGrid (F ∘ u) D) : d.choose r ≤ r*(D*L)+1 := by
  choose v k using c
  let T := (univ : Finset (Fin d)).powersetCard r
  let s := fun P : Finset (Fin d) => ∑ i ∈ P, v i
  have y (i : Fin d) : v i ≤ D*L := by
    have e := mul_le_mul_of_nonneg_left (l i) (Nat.cast_nonneg (α:=ℝ) D)
    rw [show (D:ℝ)*F (u i) = v i from k i] at e
    exact_mod_cast e
  have t : Set.MapsTo s ↑T ↑(range (r*(D*L)+1)) := by
    intro P z
    have e := (mem_powersetCard.mp z).2
    exact mem_range.mpr (Nat.lt_succ_of_le (by
      simpa [s,e] using P.sum_le_card_nsmul v (D*L) (fun i _ => y i)))
  have z : Set.InjOn s ↑T := by
    intro P i Q j e
    refine subsets h a b m (mem_powersetCard.mp i).2 (mem_powersetCard.mp j).2 ?_
    apply mul_left_cancel₀ (by positivity : (D:ℝ) ≠ 0)
    have w (i : Fin d) : (D:ℝ)*F (u i) = v i := k i
    simp only [mul_sum,w,← Nat.cast_sum]
    exact congrArg Nat.cast e
  simpa [T,card_powersetCard] using card_le_card_of_injOn _ t z

end ClockNetwork.AlternatingSum
