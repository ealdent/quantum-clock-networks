import Formal.ClockSumCapacityGroup

/-!
Count all ordered words by the value of their sum. An exact obstruction forces at least (d divided by the state rank) to the n distinct sums, with no arithmetic hypothesis.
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


def sums (A : Fin d → ℝ) (n : ℕ) :=
  univ.image (PhaseDrift.frequency (I:=Fin n) A)

theorem count (h : State ρ) (a : Alphabet F ρ u) (m : ¬Can F ρ n) :
    d ^ n ≤ ρ.rank ^ n * (sums (F ∘ u) n).card := by
  have p : ∀ x ∈ (univ : Finset (Fin n → Fin d)),
      PhaseDrift.frequency (F ∘ u) x ∈ sums (F ∘ u) n :=
    fun x b => mem_image_of_mem _ b
  have g := card_le_mul_card_image_of_maps_to p (ρ.rank ^ n) (by
    intro y _
    rw [← Fintype.card_fin n] at m
    have b : SliceRead.Flat (PhaseDrift.frequency (F ∘ u))
        (univ.filter fun x : Fin n → Fin d => PhaseDrift.frequency (F ∘ u) x = y) :=
      fun i v j w => ((mem_filter.mp v).2).trans (mem_filter.mp w).2.symm
    simpa using group h a m _ b)
  simpa using g

theorem pigeonhole (h : State ρ) (a : Alphabet F ρ u)
    (g : ρ.rank ^ n * (sums (F ∘ u) n).card < d ^ n) :
    Can F ρ n := by
  by_contra m
  exact g.not_ge (count h a m)

theorem band_letters (p : 0 < r) (q : Function.Injective A) :
    Alphabet (ExchangeRead.localFreq A) (band d r) (fun i => (i,i)) := by
  refine ⟨fun i => ⟨(i,i),?_⟩,q⟩
  rw [population p]
  exact inv_ne_zero (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne')

end ClockNetwork.SumCapacity
