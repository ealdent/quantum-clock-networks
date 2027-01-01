import TorusSharpEvolution

/-! # Ehrenfest and Duhamel identities for decoded graph observables -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

variable {r d κ : ℝ} {L : Op D} {A : Path ↥neutral}
  {B : ℝ → ↥neutral →L[ℂ] ↥neutral} {Y : ℝ → ↥neutral}

namespace Evolves
variable (law : Evolves A κ L d B)
include law

theorem strong (hy : ∀ t, Scaled L d (A.U κ r t x) (Y t)) (t : ℝ) :
    HasDerivAt Y (A.generator κ t (Y t) + B t (A.U κ r t x)) t := by
  have hv := hy r
  rw [A.U_self,ContinuousLinearMap.one_apply] at hv
  obtain ⟨Z,_,hz⟩ := law.advance r hv
  have he : Y = Z := funext fun t =>
    Scaled.unique law.symmetric law.nonzero (hy t) (hz t).1
  rw [he]
  exact (hz t).2.1

/-- The force expectation is the exact derivative even on an entangled state. -/
theorem expectation (hy : ∀ t, Scaled L d (A.U κ r t x) (Y t)) (t : ℝ) :
    HasDerivAt (fun u => ⟪A.U κ r u x,Y u⟫_ℂ)
      ⟪A.U κ r t x,B t (A.U κ r t x)⟫_ℂ t :=
  ehrenfest A κ r x (Z:=fun u => B u (A.U κ r u x)) (law.strong hy) t

theorem identity (hy : ∀ t, Scaled L d (A.U κ r t x) (Y t)) (t : ℝ) :
    Y t = A.U κ r t (Y r) + ∫ z in r..t, A.U κ z t (B z (A.U κ r z x)) :=
  forced_duhamel A κ r (Z:=fun u => B u (A.U κ r u x)) (law.strong hy)
    (law.continuous.clm_apply ((A.U_continuous κ r).clm_apply continuous_const)) t

variable {S : ℕ → ↥neutral →L[ℂ] ↥neutral}

/-- The domain test may be made at any clock time. -/
theorem bounded (hs : Recovers L d S) (x : ↥neutral) (r t : ℝ) :
    (∃ M : ℝ, ∀ n, ‖S n (A.U κ r t x)‖ ≤ M) ↔ ∃ M : ℝ, ∀ n, ‖S n x‖ ≤ M := by
  rw [← hs.finite,← hs.finite,law.iff_domain]

theorem propagated (hs : Recovers L d S) (r : ℝ) (hx : Scaled L d x y) :
    ∃ Y : ℝ → ↥neutral, Y r = y ∧
      (∀ t, Tendsto (fun n => S n (A.U κ r t x)) atTop (𝓝 (Y t))) ∧
      (∀ t, HasDerivAt (fun z => ⟪A.U κ r z x,Y z⟫_ℂ)
        ⟪A.U κ r t x,B t (A.U κ r t x)⟫_ℂ t) ∧
      (∀ t, Y t = A.U κ r t y + ∫ z in r..t, A.U κ z t (B z (A.U κ r z x))) := by
  obtain ⟨Y,hY,hy⟩ := law.advance r hx
  have hg : ∀ t, Scaled L d (A.U κ r t x) (Y t) := fun t => (hy t).1
  exact ⟨Y,hY,fun t => (hs.limit _ _).mp (hg t),law.expectation hg,
    fun t => by rw [← hY]; exact law.identity hg t⟩

#print axioms strong
#print axioms expectation
#print axioms identity
#print axioms bounded
#print axioms propagated
end Evolves

end ADM.Quantum.Sharp.Free
