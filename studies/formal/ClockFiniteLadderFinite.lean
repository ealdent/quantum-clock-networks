import Formal.ClockFiniteLadderGrid

/-!
Instead of independent levels at all lengths, require
that occupations can be read from sums only up through
the budget ruled out by the lower bound. The uniform
upper bound still works at the next length.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteLadder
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


open PhaseDrift

def Distinguishes (A : Fin d → ℝ) (m : ℕ) :=
  ∀ {I : Type} [Fintype I], Fintype.card I ≤ m → ∀ x y : I → Fin d,
    PhaseDrift.frequency A x = PhaseDrift.frequency A y →
    PhaseDrift.counts x = PhaseDrift.counts y

theorem short (p : Distinguishes A m) (g : Fintype.card I ≤ m) (r : ℕ) :
    ResolvesOn (ExchangeRead.localFreq A) (band d r) I := by
  intro x y u v e D
  let w := fun i => D (i,i)
  have k (x : I → Site d) (q : Live (band d r) x) :
      tag D x = ∏ i, w i ^ PhaseDrift.counts (Prod.fst ∘ x) i := by
    rw [PhaseDrift.prod_counts]
    apply prod_congr rfl
    intro j _
    obtain ⟨i,b⟩ := q j
    exact congrArg D (Prod.ext rfl (present b).1.symm)
  rw [k x u,k y v,p g (Prod.fst ∘ x) (Prod.fst ∘ y) e]

theorem necessary (a : State ρ) (p : Possible (Unknown F) F ρ n)
    (c : ∀ (I : Type) [Fintype I], Fintype.card I ≤ n → ResolvesOn F ρ I) :
    Enough F ρ n := by
  obtain ⟨I,y,k,v,M,f,h,z,_,⟨t,rfl⟩,u⟩ := p
  apply OrbitRead.obstruction a
  refine ⟨I,y,k,v,M,f,h,?_,_,Epoch.unit F t,u⟩
  apply force_at a h OrbitRead.one (c I k) (ExchangeRead.short _)
  intro j
  rw [Batch.start,one_mul]
  exact z _ ⟨_,rfl⟩

theorem enough (a : State ρ) (g : ExchangeRead.Stationary F ρ) (L : Z → ℝ)
    (u : Enough L ρ n) : Possible (Unknown L) L ρ n := by
  have m : ∀ e, Unknown L e → UnitPhases e := by
    rintro _ ⟨t,rfl⟩
    exact Epoch.unit _ _
  exact PhaseDrift.sufficient m ⟨_,0,rfl⟩ ((OrbitRead.classification a g).mpr u)

end ClockNetwork.FiniteLadder
