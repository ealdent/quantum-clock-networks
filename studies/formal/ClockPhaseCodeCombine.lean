import Formal.ClockPhaseCodePatch

/-!
Join the protected times and the correction. This is an exact
finite rule for the physical energies, with no residual error.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {a ε z : ℝ} {r : Fin 28 → ℝ}
open Onset Onset.Past FiniteDial
variable {Y : Type} [Fintype Y] {p : ℝ}
namespace Patch
variable (P : Patch a p r Y)

def times := Sum.elim r P.time

def mass := Sum.elim (fun _ : Fin 28 => p) P.prob

theorem complete (g : labels) :
    ∑ i, (P.mass i:ℂ) * rotation (gap a g) (P.times i) = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [mass,times,Sum.elim_inl,Sum.elim_inr,← mul_sum,P.cancel,neg_mul,add_neg_cancel]

def rule (v : 0 < p) : Rule levels a (Fin 28 ⊕ Y) where
  time := P.times
  prob := P.mass
  positive i := by
    cases i with
    | inl _ => exact v
    | inr j => exact P.positive j
  total := by
    rw [Fintype.sum_sum_type]
    simp only [mass,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,P.total]
    push_cast
    ring
  zero i j m := by
    obtain ⟨g,e|e⟩ := all_gaps a i j m
    · rw [← e]; exact P.complete g
    have h := congrArg (conj : ℂ → ℂ) (P.complete g)
    simpa only [map_sum,map_mul,Complex.conj_ofReal,flip_time,e,neg_neg,map_zero] using h

theorem injective (e : Function.Injective r) : Function.Injective P.times := by
  rintro (i|i) (j|j) q
  · exact congrArg Sum.inl (e q)
  · exact ((P.before j i).ne' q).elim
  · exact ((P.before i j).ne q).elim
  exact congrArg Sum.inr (P.distinct q)

theorem earlier (m : ∀ k, k ≠ 0 → r k < z)
    (i : Fin 28 ⊕ Y) (w : i ≠ .inl 0) : P.times i < z := by
  cases i with
  | inl k => exact m k (fun h => w (congrArg Sum.inl h))
  | inr j => exact (P.before j 1).trans (m 1 (by decide))

end Patch

end ClockNetwork.PhaseCode
