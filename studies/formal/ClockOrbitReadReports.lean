import Formal.ClockOrbitReadSignals

/-!
The reader returns a direction or abstains. It never
reports the wrong sign and has strictly positive chance
for each correct sign. These guarantees are uniform in
the shared phases, including an unknown origin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrbitRead
open Readout Resonance Register Offset Apparatus Grouped

open CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

-- Use the same classical equality instances as in Batch.chance and BinarySign.mat.
attribute [-instance] Subtype.instDecidableEq Fintype.decidablePiFintype

structure Conclusive (H F : Z → ℝ) (ρ : Mat Z) (a : I → ℝ)
    (U : Bool → Operator (I → Z)) : Prop where
  measurement : Reservoir.POVM (Abstain.record U)
  laws : ∀ o, Legal H (Abstain.record U o)
  exact : ∀ f, ∀ d, UnitPhases d → Batch.chance (U f) F ρ a d (!f) = 0
  reports : ∀ f, 0 < Batch.chance (U f) F ρ a 1 f

variable {a : I → ℝ} {U : Bool → Operator (I → Z)}

theorem uniform (c : Conclusive H F ρ a U) :
    ∃ r > (0:ℝ), ∀ f d, UnitPhases d → ∀ t,
      Batch.chance (U f) F ρ a (start F t d) (!f) = 0 ∧
      r ≤ Batch.chance (U f) F ρ a (start F t d) f := by
  refine ⟨_,lt_min (c.reports true) (c.reports false),fun f d p t => ?_⟩
  have e := unit_start F t p
  refine ⟨c.exact f _ e,?_⟩
  have g : Legal H (U f) := c.laws (some f)
  rw [blind g e]
  cases f
  · exact min_le_right ..
  exact min_le_left ..

theorem necessary (h : State ρ) (c : Conclusive H F ρ a U) :
    Enough F ρ (Fintype.card I) :=
  Batch.lower h ((Abstain.proper.mpr c.measurement).1 true) (c.exact true) one (c.reports true)

def reader (F : Z → ℝ) (a : S → ℝ) (f : Bool) := click (signal F a f)

theorem construct (h : State ρ) (g : ExchangeRead.Stationary H ρ)
    (m : Minimal F ρ S) (b : ExchangeRead.Short F s)
    (k l : S) (e : F k ≠ F l) :
    Conclusive H F ρ (delays k s) (reader F (delays k s)) := by
  let a := delays k s
  let q := fun f => schedule F a f 1
  refine ⟨Abstain.proper.mp (device (signal F a)),all_laws m g q,?_,?_⟩
  · intro f d p
    refine (blind (legal m g (q f)) p F ρ a (!f)).trans ?_
    exact (zero h (Batch.unit F a (!f) one) (signal F a f)).mpr (null (circuit m) F a f)
  intro f
  exact (possible h (Batch.unit F a f one) (signal F a f)).mpr (detected m b k l e f)

end ClockNetwork.OrbitRead
