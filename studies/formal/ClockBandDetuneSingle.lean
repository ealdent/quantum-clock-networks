import Formal.ClockBandDetuneOrigins

/-!
In the batch convention no zero-slot or one-slot
device can give an unambiguous sign under unknown origin.
More generally a constant delay on every slot is useless.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandDetune
open Readout Resonance Register Offset Apparatus Grouped

open PhaseDrift
open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


omit [Fintype I] [Fintype Z] in
theorem same (F : Z → ℝ) {a : I → ℝ} (h : ∀ k, a k = s)
    (t : ℝ) (f e : Bool) :
    schedule F a f (ExchangeRead.phase F t) =
    schedule F a e (ExchangeRead.phase F (t + signed f s - signed e s)) := by
  funext k i
  simp only [schedule,ExchangeRead.phase,h,← ToneRead.add]
  congr 1
  ring

theorem minimum (r : Possible (Unknown F) F ρ n) : 2 ≤ n := by
  obtain ⟨I,c,k,a,M,f,_,z,_,⟨t,rfl⟩,u⟩ := r
  by_contra! b
  have v : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have e : ∃ s, ∀ i, a i = s := by
    rcases isEmpty_or_nonempty I with y|y
    · exact ⟨0,fun i => isEmptyElim i⟩
    obtain ⟨x⟩ := y
    exact ⟨a x,fun i => congrArg a (v.elim i x)⟩
  obtain ⟨s,h⟩ := e
  apply u.ne'
  rw [Batch.chance,same F h t f (!f)]
  exact z _ ⟨_,rfl⟩

theorem at_least_two (h : State ρ) (l : s < t)
    (r : Possible (Origins F s t) F ρ n) : 2 ≤ n :=
  minimum ((any_interval h l).mp r)

end ClockNetwork.BandDetune
