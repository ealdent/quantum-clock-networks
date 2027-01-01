import DeSitterWickPowers

/-! # Arbitrary fixed words of switched TT vertices at a common cutoff

The operators can use different pulses. Composition is ordered from right
to left. A product of integrated operators is distinct from a time-ordered
simplex integral. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


abbrev Pulse (e : Catalog) := {B : Coeffs e // Rapid e B ∧ Hermitian e B}

variable (e : Catalog) (c t : ℝ)

def play : List (Pulse e) → Module.End ℂ (↥(fast e c t))
  | [] => 1
  | u :: us => action e c t u.val u.property.1 * play us

def playFinite (s : Finset Site) : List (Pulse e) → Module.End ℂ (↥(core e c t))
  | [] => 1
  | u :: us => finiteOp e c t u.val s * playFinite s us

def promote (x : core e c t) : fast e c t := ⟨x.val,core_fast e c t x.property⟩

theorem stable_words (x : core e c t) (us : List (Pulse e)) :
    Stable e c t (fun s => promote e c t (playFinite e c t s us x))
      (play e c t us (promote e c t x)) := by
  induction us with
  | nil => exact stable_const e c t (promote e c t x)
  | cons u us ih =>
    rw [play,Module.End.mul_apply]
    have h := stable_step e c t u.val u.property.1 u.property.2 ih
    have he : (fun s => finiteAction e c t u.val s u.property.1
        (promote e c t (playFinite e c t s us x))) =
        fun s => promote e c t (playFinite e c t s (u :: us) x) := by
      funext s
      exact Subtype.ext (finiteAction_core e c t u.val s u.property.1 u.property.2 _)
    rw [he] at h
    exact h

theorem words_limit (x : core e c t) (us : List (Pulse e)) :
    Tendsto (fun s => (playFinite e c t s us x).val) atTop
      (𝓝 (play e c t us (promote e c t x)).val) :=
  stable_limit e c t (stable_words e c t x us)

#print axioms realized
#print axioms interaction_vertex
#print axioms switched
#print axioms vacuum_act
#print axioms closure_symmetric
#print axioms odd
#print axioms powers_graph
#print axioms core_powers_limit
#print axioms words_limit
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
